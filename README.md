# Gleanash sync model

**English** | [한국어](README.ko.md) | [日本語](README.ja.md) | [简体中文](README.zh.md)

A mathematical model of how Gleanash keeps its data consistent,
written in Lean 4 (with Mathlib) and ProVerif.

Gleanash is an end-to-end encrypted image library with no server. Every device of a library holds a
full replica of the (sealed) records and syncs with the others peer to peer, through a small relay that
sees only ciphertext. Nothing is authoritative, devices go offline for weeks, get restored from backups,
are lost, and are removed. This repository states precisely what such a system can promise, and proves it.

It is a **model**, not an implementation: a model says what the system must do and under which
assumptions, so that the claim can be checked by a machine instead of argued about. The proofs matter
less than the statements: a theorem here is a sentence like *"if two replicas hold the same vector they
hold the same versions"* or *"a removed device's later writes appear nowhere"*, and a counterexample
here is an actual run in which a plausible rule fails.

## What is modelled

| layer | the question | files | labels |
|---|---|---|---|
| Causal store | Which versions does a replica keep, and do replicas that saw the same writes agree? | `Store`, `Necessity`, `KindM` | |
| Merge | What does the screen show of the versions that are left? | `Merge` | |
| Identity and local durability | What keeps "a dot names one content forever" true across crashes, copies and restores? | `Identity`, `IdentityNecessity`, `Durable`, `Tabs` | U1–U6, D1–D5 |
| Sync engine | Do two peers converge, are acknowledgements honest, does the engine make progress? | `Engine`, `EngineInv`, `EngineProgress`, `EngineDigest`, `Engine2`, `Engine2Inv`, `Engine2Pair`, `Engine2Step`, `Engine2Progress` | Y1–Y5 |
| Files | When may a cache drop an original, how does an archive get one, how are files deleted? | `Blobs`, `BlobsCex`, `BlobsKey`, `BlobsTunnel`, `BlobsProgress`, `BlobsGrace`, `F2Full` | F1–F7 |
| Locked folders and keys | Who sees what behind a locked folder, and which key opens it after a password change? | `Tree`, `TreeBuild`, `Locks`, `Vault`, `Keys`, `KeyEpochs` | V1–V4, K1–K2 |
| What a user may rely on | Five plain-language promises, as far as they hold | `UserProps`, `Joint` | E1–E5 |
| Equal content shown as one entry | Can merging duplicates lose or resurrect anything? | `Dedupe` | G1–G8 |
| Removing a device | After a device is disconnected and keys rotate, what can it still read or write? | `Epochs`, `EpochIds`, `Follow`, `Secrecy`, `Branches`, `EpochStore` | R1–R6 |
| File format | Sealing a file as segments equals sealing it whole | `Segments` | |
| Handshake and pairing | Peer authentication, forward secrecy, pairing, a broken ML-KEM | `proverif/*.pv` | P1–P5 |

The Lean files are in `SyncModel/`; `SyncModel.lean` imports all of them except `Segments`, which is
built by name (`lake build SyncModel.Segments`).

A short vocabulary: a **replica** is one device's copy. A **dot** (device id plus counter) names one
write; a **vector** says which dots a replica has seen; a **tomb** records a deletion; an **archive**
device keeps every original, a **cache** device keeps records and the files it has opened; an **epoch**
is the period between two key rotations, started when a device is removed.

## How to read it

- Every file starts with a docstring that states what it models and what it proves. Read that first,
  then the statements of the theorems; the proofs are for the machine.
- Labels such as `U1`, `F2`, `Y3`, `R4` name the propositions of a layer; a letter and a number such
  as `A9` or `G4` names a finding (a place where an earlier rule of the system failed under the model,
  and the rule that fixed it). A `§` number is a section label of the application's design document,
  which is not published here; it is kept only as a stable name for a rule.
- **Negative results are theorems too.** Files and theorems with `Cex`, `Necessity` or `breaks` in
  their name show a concrete run in which a rule fails, or that a check cannot be dropped
  (`needFull_needed`, `gap_needed`, `copy_elsewhere_breaks_u1`, `restore_breaks_u1`). They are the
  reason the rules read the way they do.
- Names in backticks that look like code (`Store::open`, `merge_item`, `fetch_for_peer`) are names from
  the application's implementation that a definition mirrors. They are for orientation only; nothing
  here depends on them.
- The models were first written from the application's code, and the application is tested against
  them with randomised refinement tests (the real code is run on random histories and the model's
  invariants and transitions are checked at every step). Those tests live with the application and are
  not part of this repository.

## Assumptions and scope

- A dot and a stamp are unique. The store and merge layers rely on it, and the identity layer is the
  one that proves what keeps it true (under the clean-marker rule).
- Stamps are above everything the writer had merged (a hybrid logical clock that observes before it
  ticks). A clock at its maximum value is the known exception.
- Payloads and real cryptography are not modelled in Lean: sealing is symbolic. Pairing and transport
  encryption are modelled in ProVerif's symbolic (Dolev–Yao) model.
- Some models allow more behaviour than the application does (for example, pruning any tombstone), so
  the theorems about them are stronger than needed.
- Every proof is free of `sorry`, `axiom` and `native_decide`; the export script checks that on every
  publish.

## Check the proofs

Lean is pinned in `lean-toolchain` and Mathlib in `lakefile.toml` / `lake-manifest.json`.

```
# install elan (https://github.com/leanprover/elan), then:
lake exe cache get      # once: Mathlib's prebuilt cache
lake build              # ends without errors when every theorem holds
lake build SyncModel.Segments
```

Without the cache a full build takes a long time; with it, under ten minutes on a fast machine
(7.5 minutes measured, cache download included).

## Check the protocol models

`proverif/` holds the symbolic models of the handshake (an ephemeral ML-KEM-1024 exchange and the HPKE psk-mode key schedule; no classical key exchange),
the session frames and the pairing, as ProVerif 2.05 files: `hs.pvl` is the shared library; `p1_p2.pv`
(peer authentication, the relay's view), `p3.pv` (forward secrecy: recorded sessions stay secret when the library key leaks later), `p4.pv` / `p4b.pv` (pairing, the
code kept secret or known to the attacker) and `p5.pv` (an attacker who can open any ML-KEM ciphertext, as long as the
library key never leaks). The handshake uses ML-KEM-1024 alone; a broken ML-KEM *and* a leaked library key together
are not covered. In each file a result of `false` on a sanity
query means "reachable" (wanted); on a security query it means an attack was found.

```
proverif/run.sh <path to proverif> [log dir]                          # POSIX shell
pwsh proverif/run.ps1 -ProVerif <path to proverif.exe> [-LogDir dir]   # PowerShell
```

Both rerun every query and exit with 1 if a result differs from the expected one.

## How this repository is made

It is generated from the Gleanash source tree by a script that copies the model files, rewrites
references to the rest of the source tree out of the comments (only comments change; the script
checks that), and pushes the result here. Please do not edit the files by hand; they are overwritten
on the next sync.

## License

Copyright 2026 Ninthcell Studio. Licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE).

# Gleanash 同步模型

[English](README.md) | [한국어](README.ko.md) | [日本語](README.ja.md) | **简体中文**

用 Lean 4(使用 Mathlib)和 ProVerif 写成的数学模型,描述 Gleanash 如何保持数据一致。

Gleanash 是一个没有服务器的端到端加密图片库。同一个图库的每台设备都保存(已封存的)记录的完整副本,并通过一个只能看到密文的小型中继,彼此点对点同步。没有哪台设备是权威,设备会离线数周、从备份中恢复、丢失、被移除。本仓库精确地写出这样的系统能够承诺什么,并给出证明。

它是**模型**,不是实现:模型说明系统必须做到什么、在什么假设下做到,这样论断可以由机器检查,而不是靠争论。命题比证明更重要。这里的定理是类似*“两个副本的向量相同,则它们持有的版本相同”*或*“被移除设备之后的写入不会出现在任何地方”*的句子,而反例是某条看似合理的规则确实失效的一次具体运行。

## 模型涵盖什么

| 层 | 问题 | 文件 | 标签 |
|---|---|---|---|
| 因果存储 | 副本保留哪些版本?见过相同写入的副本是否一致? | `Store`、`Necessity`、`KindM` | |
| 合并 | 对留下的版本,界面显示什么? | `Merge` | |
| 身份与本地持久性 | 经历崩溃、拷贝和还原之后,“一个 dot 永远只指一份内容”靠什么保持成立? | `Identity`、`IdentityNecessity`、`Durable`、`Tabs` | U1–U6、D1–D5 |
| 同步引擎 | 两个对等端是否收敛?确认(ack)是否诚实?引擎是否有进展? | `Engine`、`EngineInv`、`EngineProgress`、`EngineDigest`、`Engine2`、`Engine2Inv`、`Engine2Pair`、`Engine2Step`、`Engine2Progress` | Y1–Y5 |
| 文件 | 缓存何时可以丢弃原件?归档如何获得原件?文件如何删除? | `Blobs`、`BlobsCex`、`BlobsKey`、`BlobsTunnel`、`BlobsProgress`、`BlobsGrace`、`F2Full` | F1–F7 |
| 锁定的文件夹与密钥 | 锁定的文件夹后面谁能看到什么?改密码之后哪把密钥能打开? | `Tree`、`TreeBuild`、`Locks`、`Vault`、`Keys`、`KeyEpochs` | V1–V4、K1–K2 |
| 用户可以依赖什么 | 用日常语言写下的五条承诺,在多大范围内成立 | `UserProps`、`Joint` | E1–E5 |
| 相同内容显示为一项 | 合并重复项会不会丢失或复活什么? | `Dedupe` | G1–G8 |
| 移除设备 | 设备被断开、密钥轮换之后,它还能读什么、写什么? | `Epochs`、`EpochIds`、`Follow`、`Secrecy`、`Branches`、`EpochStore` | R1–R6 |
| 文件格式 | 把文件按分段封存,等同于整体封存 | `Segments` | |
| 握手与配对 | 对等端认证、前向保密、配对、ML-KEM 被攻破的情形 | `proverif/*.pv` | P1–P5 |

Lean 文件在 `SyncModel/` 中。`SyncModel.lean` 导入除 `Segments` 之外的全部文件,`Segments` 按名字单独构建(`lake build SyncModel.Segments`)。

几个术语:**副本(replica)**是一台设备的拷贝。**dot**(设备 id 加计数器)是一次写入的名字;**向量(vector)**表示副本见过哪些 dot;**tomb** 记录一次删除。**归档(archive)**设备保存全部原件,**缓存(cache)**设备只保存记录和打开过的文件。**纪元(epoch)**是两次密钥轮换之间的时期,在移除设备时开始。

## 怎么读

- 每个文件都以 docstring 开头,说明它建模什么、证明什么。请先读它,再读定理的陈述;证明是给机器看的。
- 像 `U1`、`F2`、`Y3`、`R4` 这样的标签是某一层命题的名字;像 `A9`、`G4` 这样字母加数字的是发现(finding),即系统早先的某条规则在模型面前失效之处,以及修复它的规则。`§` 编号是应用设计文档的章节标签,该文档在此未公开,保留它们只是为了给规则一个稳定的名字。
- **否定的结果同样是定理。** 名字里带 `Cex`、`Necessity` 或 `breaks` 的文件和定理,展示某条规则失效的具体运行,或者说明某项检查不能去掉(`needFull_needed`、`gap_needed`、`copy_elsewhere_breaks_u1`、`restore_breaks_u1`)。规则之所以写成现在这样,原因就在这里。
- 反引号里看起来像代码的名字(`Store::open`、`merge_item`、`fetch_for_peer`)是定义所对应的应用实现中的名字,只用于帮助定位,这里没有任何内容依赖它们。
- 模型最初是根据应用的代码写成的,应用则通过随机的对应测试(refinement test)与模型对照:用随机历史运行真实代码,并在每一步检查模型的不变式和转移。这些测试属于应用本身,不在本仓库中。

## 假设与范围

- dot 和戳(stamp)是唯一的。存储层和合并层依赖这一点,身份层证明是什么使它保持成立(在干净标记(clean marker)规则下)。
- 戳大于写入者已合并的一切(混合逻辑时钟,先 observe 再 tick)。时钟到达最大值是已知的例外。
- 载荷和真实的密码学在 Lean 中不建模,封存按符号处理。配对和传输加密用 ProVerif 的符号(Dolev–Yao)模型处理。
- 有些模型允许的行为比应用更多(例如清理任意 tomb),因此关于它们的定理比需要的更强。
- 所有证明都不含 `sorry`、`axiom` 和 `native_decide`;export 脚本在每次 publish 时都会检查这一点。

## 检查证明

Lean 版本固定在 `lean-toolchain`,Mathlib 固定在 `lakefile.toml` 和 `lake-manifest.json`。

```
# 先安装 elan(https://github.com/leanprover/elan),然后:
lake exe cache get      # 只需一次:Mathlib 的预构建缓存
lake build              # 所有定理都成立时无错误结束
lake build SyncModel.Segments
```

没有缓存时完整构建要很久;有缓存时,在较快的机器上不到十分钟(实测含缓存下载共 7.5 分钟)。

## 检查协议模型

`proverif/` 中是握手(临时 ML-KEM-1024 交换与 HPKE psk 模式的密钥调度,没有传统密钥交换)、会话帧和配对的符号模型,为 ProVerif 2.05 文件。`hs.pvl` 是共享库;`p1_p2.pv`(对等端认证、中继所能看到的)、`p3.pv`(前向保密:库密钥日后泄露,已记录的会话仍保密)、`p4.pv` / `p4b.pv`(配对:配对码保密,或攻击者已知配对码)和 `p5.pv`(攻击者能打开任意 ML-KEM 密文,只要库密钥不泄露仍然安全)。握手只使用 ML-KEM-1024,因此 ML-KEM 被攻破且库密钥同时泄露的情形不在范围内。在每个文件里,健全性查询的 `false` 表示“可达”(期望的结果),安全性查询的 `false` 表示找到了攻击。

```
proverif/run.sh <proverif 路径> [日志目录]                                # POSIX shell
pwsh proverif/run.ps1 -ProVerif <proverif.exe 路径> [-LogDir 目录]         # PowerShell
```

两者都会重新运行所有查询,结果与预期不符时以退出码 1 结束。

## 本仓库是怎么生成的

它由脚本从 Gleanash 源码树生成:复制模型文件,把注释中指向源码树其他部分的引用改写掉(只有注释会变,脚本会检查这一点),然后把结果推送到这里。请不要手工编辑这些文件,下次同步会覆盖它们。

## 许可证

Copyright 2026 Ninthcell Studio。以 Apache License 2.0 发布,详见 [LICENSE](LICENSE)。

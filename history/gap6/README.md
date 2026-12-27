# 普通 EH 条件下的孪生素数或近似哥德巴赫二选一
# Twin primes or approximate Goldbach under ordinary Elliott–Halberstam

## 最新双侧结果 / Latest verified two-sided result (2026-12-27)

假设普通 EH 猜想成立，则至少一个结论成立：无限多个精确差 2 素数对；或者每个充分大的 6 倍数 N 同时满足 (G(N−2) ∨ G(N)) ∧ (G(N) ∨ G(N+2))，且每个充分大的偶数距离某个真哥德巴赫数至多 2。G(N) 表示两个真素数之和。此为全局条件性析取，不单独证明任一分支，不证明无条件哥德巴赫猜想。

Under ordinary EH alone, either infinitely many twin primes exist, or the two-sided alternatives hold on all sufficiently large multiples of six and every sufficiently large even integer is within distance 2 of a true Goldbach number.

- [Exact statement and verification](twin-bothsides/README.md)
- [Complete Lean source and audit archive](EH-TwinOrBothSides-verified-source.zip), SHA256 `90e569ac152de0b70feeb6e8aeb2b92f26df06f1f3b4edb97a3c8e7dc3a9e5a5`.
- 324/324 modules; 46145 declarations replayed in an empty trust-zero kernel; graph verified; only standard axioms. No explicit numerical EH threshold is claimed for the twin-prime disjunction. Not external peer review.

## Verified extension: exact gap six or all-even two-sided approximate Goldbach (2026-12-27)

Under ordinary EH alone, either infinitely many prime pairs p,p+6 exist, or for every sufficiently large even integer N both (G(N-6) or G(N)) and (G(N) or G(N+6)) hold. G denotes a sum of two genuine primes. This global disjunction asserts neither branch separately and does not establish exact Goldbach for every N.

- [Exact statement and verification](gap6-all-even-bothsides/README.md)
- [Complete Lean source and audit archive](EH-Gap6AllEven-bothsides-verified.zip), SHA256 `a4d98ac130b660a26691fe98cca5b2bbca14694a817bb28b438fc4684d0ebac3`.
- 324/324 modules; 3161 separately audited theorems; 46155 declarations replayed in an empty trust-zero kernel; graph verified with only standard axioms. No explicit numerical EH threshold is claimed for this extension. Not external peer review.


## Earlier gap-six and one-sided archives

### 普通 EH 下的差六素数与哥德巴赫全局二选一

本版本公开存档，仅用于研究时间戳与独立复核。用普通 Elliott–Halberstam 假设证明题目的全局二选一，并给出更强的中央三列结论。除全层级版外，本包证明了一个预先定义的固定有理层级 t < 1 已经足够。t 由非负表的无解条件确定，目前没有数值上界优于 1 的显式计算。每个入口可单独使用对数素数版或 von Mangoldt 版 EH。这里没有声称证明 EH、任何单一分支或 θ = 0.999999 的充分性。

## 阅读入口

| 文件 | 用途 |
|---|---|
| Theorem_ZH.md | 中文精确陈述、逻辑归约和证明导读 |
| Theorem_EN.md | English statement and verification guide |
| Proof_EN.md | 完整数学论证，第 9 节给出固定层级的推导 |
| Lean/EHReflect/OneContract.lean | 独立声明单个固定层级的普通 EH 和目标 |
| Lean/EHReflect/OneConclusion.lean | fixed_result、fixed_theta、fixed_psi 三个入口 |
| Lean/EHReflect/ResolutionCutoff.lean | 不依赖真实素数的统一筛宽矛盾 |
| Lean/EHReflect/OneBoard.lean | 单层级 EH 产生真实反例表的全链估计 |
| Lean/EHReflect/Contract.lean | 只导入 mathlib 的独立题目陈述 |
| Lean/EHReflect/CrossCheck.lean | 用实际证明项直接核对两个假设和两个结论 |
| Lean/EHReflect/Explicit.lean | 实指数、对数素数形式的完全展开命题 |
| Lean/EHReflect/PsiStatement.lean | von Mangoldt 形式的完全展开命题 |
| Lean/EHReflect/Conclusion.lean | 固定整数指数趋于 1 的原始主定理 |
| reports/13_普通EH的标准形式与题目核对.md | 素数幂误差和两版 EH 的逐层等价 |
| reports/14_完整依赖与空内核重放.md | 前一份 308 模块版本的核验方法 |
| reports/15_固定层级的统一筛宽证明.md | 固定层级、常数、量词和未定数值 |
| reports/16_固定层级版复核.md | 323 模块版的完整复核记录 |
| reports/Lean_audit_v15.txt | 从空项目产物目录构建的逐模块日志 |
| reports/dependencies.tsv | 全部项目证明和内核声明的传递依赖图 |

可选的附加验证包括 Rust 内核 nanoda 对全部安全声明的传递闭包的核验，以及 Lean4Lean 对项目的逐模块验证。extra/cross.py 可复现这两项。报告 16 说明了所需版本、对照实验及 Lean4Lean 单独重放标准库时遇到的限制。

本包另保留第 08 至 11 份中文阶段记录。其中的“尚待完成”只描述该记录产生时的状态。当前结果以 OneContract.lean、OneConclusion.lean、Contract.lean、CrossCheck.lean 和完整复验为准。所有证明模块位于 Lean/EHReflect/。Audit.lean、Replay.lean、CompilerAudit.lean 均为证明导入图之外的审计工具。

## 完整复验

进入 Lean 子目录。实测环境为官方 Linux Lean 4.19.0，mathlib4 的 Git 提交为 c44e0c8ee63ca166450922a373c7409c5d26b00b，使用其固定 lake-manifest.json。请确保 lean 在 PATH 中。若已有该版本已构建的干净 mathlib4 工作树和依赖，可直接执行

~~~sh
MATHLIB_DIR=/absolute/path/to/mathlib4 python3 check.py
~~~

若从空依赖目录开始，按固定 lakefile.toml 准备依赖，再运行同一入口

~~~sh
lake update
lake exe cache get
python3 check.py
~~~

后一路径需要 GitHub 与官方缓存可达。check.py 每次新建临时目录，从源码编译所有项目模块，打印源文件摘要、关键定理的公理、独立审计、空内核重放与二次依赖图遍历。默认两个并行编译任务，内存较小时可设 EH_JOBS=1。以最后的 VERIFICATION PASS 为完整通过标记。无需安装第三方 Python 包。全流程需要时间，图遍历可单独快速复验

~~~sh
python3 verify_graph.py ../reports/dependencies.tsv
~~~

这条命令只核对随包的图。证明、数学假设和复现环境应分别审查。独立复核结果见 reports/Independent_Verification.md。

## Ordinary EH: twin-prime / N+2 disjunction (verified 2026-12-27)

The independent [gap-two version](twin-plus2/README.md) proves under ordinary EH alone that either infinitely many twin prime pairs exist, or every sufficiently large multiple of six has N or N+2 a sum of two true primes. It includes the complete Lean 4.19 source, 323/323 module verification, the standard-axiom audit and empty-kernel replay. It does not claim either branch separately or a numerical level for this version. The earlier gap-six versions are unchanged.

- [Complete source archive](EH-TwinOrAdjacent-plus2-verified-source.zip), SHA256 `e677257d08f7421370fa98381782ed0348821b9ca8083d6c3a9bc90df1613d08`.
- [Scope and verification guide](twin-plus2/README.md).

## Explicit ordinary EH level: gap-six disjunction (verified v38, 2026-12-27)

The independent [v38 verification package](explicit-level-v38/README.md) proves the gap-six / adjacent Goldbach disjunction for sufficiently large multiples of six under ordinary EH at any fixed exponent theta >= 1 - 2^(-13378), theta < 1. The previous results remain unchanged. The 767-module Lean audit, empty-kernel replay and dependency graph passed; this is conditional, with neither branch claimed separately.

## Explicit ordinary EH level: gap-six disjunction (verified v44, 2026-12-27)

The [v44 verification package](explicit-level-v44/README.md) reduces the explicit sufficient exponent to theta >= 1 - 2^(-2434), theta < 1, for the same gap-six / adjacent Goldbach disjunction on sufficiently large multiples of six. All 881 modules, standard-axiom audit, empty-kernel replay and dependency graph passed. The gap-two and all-even versions are unchanged. This is a conditional theorem, not a claim of either arm separately.\n
## Explicit ordinary EH level: K = 885 (verified 2026-12-28)

The [K=885 verification package](explicit-level-k885/README.md) proves the same fixed gap-six / adjacent Goldbach disjunction on sufficiently large multiples of six under ordinary EH at any fixed exponent θ ≥ 1 - 2^(-885), θ < 1. All 1204 source modules, the standard-axiom audit, empty-kernel replay of 59237 declarations, and dependency graph passed. This is conditional; it does not attach K=885 to the separately published twin-prime or all-even versions, or prove either arm individually.

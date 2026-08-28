# Colombo1928：Lean 4 完整形式化证明

[English](README.md)

本仓库给出 Colombo 1928 差幂行列式非奇异性的完整 Lean 4 形式化证明。

对任意偶数 `n ≥ 2`、两两不同的实节点 `λ : Fin n → ℝ`，以及整数指数
`d ≥ n - 1`，工程证明

```text
det [ (λᵢ - λⱼ)^d ] ≠ 0.
```

顶层定理是 [`Colombo1928/Main.lean`](Colombo1928/Main.lean) 中的
`Colombo1928.colombo1928`：

```lean
theorem colombo1928 {n d : ℕ} (h_n : 2 ≤ n) (h_n_even : Even n)
    (nodes : Fin n → ℝ) (h_nodes : Function.Injective nodes)
    (h_range : n - 1 ≤ d) :
    (diffPowMatrix nodes d).det ≠ 0
```

该声明覆盖临界次数 `d = n - 1`、全部更高奇指数，以及范围内的全部偶指数。

## 固定环境

- Lean 4.32.1
- mathlib v4.32.1

[`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json)
固定了准确的 Lean 工具链和 mathlib 修订版本。

## 构建与验证

安装 [elan](https://github.com/leanprover/elan)，克隆本仓库后运行：

```bash
lake build
lake env lean Audit.lean
```

公理审计预期输出：

```text
'Colombo1928.colombo1928' depends on axioms: [propext, Classical.choice, Quot.sound]
```

三者均为 Lean／mathlib 的标准基础。本工程没有自定义 `axiom` 声明，也没有
`sorry` 或 `admit` 占位证明。

## 证明结构

| 文件 | 职责 |
| --- | --- |
| [`Basic.lean`](Colombo1928/Basic.lean) | 差幂矩阵与奇偶转置性质 |
| [`Vandermonde.lean`](Colombo1928/Vandermonde.lean) | 移位纯幂向量的线性无关性 |
| [`Apolar.lean`](Colombo1928/Apolar.lean) | 归一化 apolar 配对 |
| [`ProjectiveRoots.lean`](Colombo1928/ProjectiveRoots.lean) | 核多项式、节点整除与射影实根计数 |
| [`SylvesterReznick.lean`](Colombo1928/SylvesterReznick.lean) | 实数幂和的射影实根数上界 |
| [`OddBranch.lean`](Colombo1928/OddBranch.lean) | 临界次数与奇指数分支 |
| [`AlternatingKernel.lean`](Colombo1928/AlternatingKernel.lean) | 奇数阶斜对称差幂矩阵的核严格交替定理 |
| [`EvenDistance.lean`](Colombo1928/EvenDistance.lean) | 极导数桥与偶指数分支 |
| [`Main.lean`](Colombo1928/Main.lean) | 汇总全部分支为最终定理 |
| [`Tests.lean`](Colombo1928/Tests.lean) | 模块测试与具体参数回归测试 |

## 范围与状态

本仓库公开 Lean 源码及其可由机器复核的定理。Lean 内核验收本身不等于外部
同行评审或历史优先权确认，本仓库不据此作相关宣称。

## 许可证

本项目采用 [Apache License 2.0](LICENSE) 开源。

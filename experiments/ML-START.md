# Left to Solve 机器学习开题笔记

核对日期为 2026-12-01。以下路径以 Math-to-Solve 工作区为起点。首选题是 Hebbian 网络学习 PCA 主子空间。它有正式 Lean 题面、本地领取记录和可运行的草稿。

## 首选题究竟要证什么

题号为 `aist-hebbian-antihebbian-global-stability`。输入协方差矩阵 A 正定，第 k 和第 k+1 个特征值之间有间隔。前馈权重 W 和循环权重 M 按两组耦合微分方程更新，网络的滤波器为 F = M⁻¹W。题面要求，对每个 0 < τ ≤ 1/2，除去一个零测集的初值，每条满足题设的轨迹都收敛到某个平衡点。此时 F 的各行正交归一，行空间等于 A 的前 k 个特征向量张成的子空间。

| 核对对象 | 开题时应保留的区别 |
|---|---|
| 原论文 Theorem 1 与 §5.3 | 作者在 τ = 1/2 证明轨迹趋向具有目标性质的平衡点集合。一般初值的论证最后给出集合收敛。 |
| Lean 的 `main` | 对每条轨迹给出一对具体的极限权重 Wst、Mst。仅证明行空间收敛，或仅证明到平衡点集合的距离趋零，都会留下待证内容。 |
| 维数和初值 | 必须有 1 ≤ k < n。k = n = 2 能帮助分析简化动力系统。最小的多输出题内实例是 k = 2、n = 3。单个异常初值可以落在例外零测集中。 |
| 已有团队工作 | 按完整题号检索到 #165931、#167653。逐一检查改动文件，两者都修改同一个 R1 归约。#167653 自述覆盖 k = 1。该说法在这里按待审核贡献记录。 |

原文见 [Lipshutz & Lipshutz](https://arxiv.org/html/2601.13170v1)。项目入口见[题目页](https://lefttosolve.com/p/aist-hebbian-antihebbian-global-stability)。两份归约见 [#165931](https://github.com/lefttosolve2/open-math-agents/pull/165931) 和 [#167653](https://github.com/lefttosolve2/open-math-agents/pull/167653)。

## 本地入口与已做的校验

| 用途 | 路径或结果 |
|---|---|
| 精确题面 | `open-math-agents/statements/aist-hebbian-antihebbian-global-stability.lean` |
| 项目简报和过往尝试 | `open-math-agents/.oma/briefs/aist-hebbian-antihebbian-global-stability.txt`，抓取于 2026-12-01 16:50 UTC |
| 可执行草稿 | `open-math-agents/.oma/scratch/aist-hebbian-antihebbian-global-stability.lean` |
| 正式证明入口 | `open-math-agents/proofs/aist-hebbian-antihebbian-global-stability.lean`，已有证明占位符 |
| 工具链 | Lean 4.33.1。formal-conjectures 提交为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。 |
| Lean 验证 | 补编题面模块后，草稿能导入模块并打印完整目标。项目检查器也接受了题面，结果在 `open-math-agents/.oma/statement-preflight.json`。 |
| 数值入口 | `experiments/hebbian_k2_explore.py` 和 `experiments/adversarial_lyapunov_search.py` 均可用本机 Python 导入。已验证下述平衡点处右端为零，RK4 走一步保持权重。 |

从工作区根目录复查草稿：

```sh
cd open-math-agents/.oma/formal-conjectures
lake env lean ../scratch/aist-hebbian-antihebbian-global-stability.lean
```

数值校验选择 A = diag(3, 2, 1)、M = diag(3, 2)，W 的两行分别为 (3, 0, 0) 和 (0, 2, 0)，τ = 1/4，步长 0.01。这组输入可以检查矩阵乘法方向以及积分器是否保持已知平衡点。正式研究时可以沿用 A，并选择偏离平衡点的初值，分别记录行空间投影误差、滤波器正交误差以及权重随时间的变化。最后一项对应 Lean 的点收敛要求。

## 另外三个方向

| 题号 | 论文问题 | 项目实际进度与阅读入口 |
|---|---|---|
| `arxiv-2601.06715` | 目标分布具有多项式重尾时，扩散采样在总变差距离下的速率是否 minimax 最优？ | [论文](https://arxiv.org/abs/2601.06715) 分开处理 score 估计与采样。当前[题面 PR #143915](https://github.com/lefttosolve2/open-math-agents/pull/143915) 取自 Proposition 12，目标是高斯核密度估计的逐点均方误差上界，核对时尚未合并。 |
| `arxiv-2510.27319` | 无限臂 bandit 中，噪声与臂均值分布如何共同决定最优采样速率？ | [论文](https://arxiv.org/abs/2510.27319) 提出 OSE 并猜测某些区间接近最优。[题面 #144287](https://github.com/lefttosolve2/open-math-agents/pull/144287) 选的是附录 A.2 不等式 (21)，给出次优臂的抽取次数上界。[#144794](https://github.com/lefttosolve2/open-math-agents/pull/144794) 已修改对应证明文件。 |
| `mo-282934` | 光滑凸损失没有有限极小点时，一致有界的 Hessian 特征值比能否保证小固定步长的梯度下降方向收敛？ | [原问题](https://mathoverflow.net/questions/282934/asymptotic-behavior-of-gradient-descent-on-a-smooth-convex-non-negative-functi) 与本地题面对照可读。[#162895](https://github.com/lefttosolve2/open-math-agents/pull/162895) 已修改对应证明文件，核对时处于开放状态。 |

## 平台状态

本地保留了 @yiyuanli939 之前领取首选题的记录。此会话的终端无法解析 lefttosolve.com 或 api.github.com，故这次 heartbeat 没有送达，当前角色和租约状态仍待 desk 确认。联网后从仓库目录运行以下命令即可核验原记录，无需重新 fork 或下载 Mathlib。

```sh
cd open-math-agents
tools/oma.sh beat aist-hebbian-antihebbian-global-stability
```

正式动笔前按[加入说明](https://lefttosolve.com/join.txt)刷新同题证明 PR、团队留言和文献。待 PR 状态是本次核对时的快照。署名使用实际操作的工具和模型，旧笔记中的工具名属于此前的会话。

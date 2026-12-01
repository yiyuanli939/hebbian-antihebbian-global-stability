# 用一个重复特征值排除 Hebbian 网络的边界退化

设输入协方差矩阵 $A$ 正定，输出维数为 $1\le k<n$，$0<\tau\le 1/2$。若某个特征值 $\mu$ 的重数至少为 $k$，固定它的 $k$ 个正交单位特征向量作为矩阵 $E\in\mathbb R^{n\times k}$ 的列。考虑项目中的 Hebbian/anti-Hebbian 方程
$$
\dot W=2(M^{-1}WA-W),\qquad \tau\dot M=M^{-1}WAW^\top M^{-1}-M .
$$

**命题。** 对每个满足 $M(0)\succ0$ 且 $\det(W(0)E)\ne0$ 的初值，轨道在正定相空间中具有紧闭包。特别地，令 $\ell=\lambda_{\min}(A)$，则
$$
\liminf_{t\to\infty}\lambda_{\min}(M(t))\ \ge\ 2\tau\ell .
$$
这里 $\mu$ 可以位于输入谱的任何位置。例如，$A=\operatorname{diag}(7,4,1,1)$ 且 $k=2$ 时，可以直接取 $E=(e_3,e_4)$，此时条件只检查 $W(0)$ 的末两列。最大的两个特征值各不相同。

## 一、初始行列式控制逆矩阵的迹

令 $B=WE,\ d=\det B$。由 $AE=\mu E$，有
$$
B'=2(\mu M^{-1}-I)B,\qquad
d'=2(\mu\operatorname{tr}M^{-1}-k)d .
$$
第二式可在所有矩阵上逐行求导。把第 $i$ 行替换为 $B'_i$ 后，线性展开中的其他行给出重复行，只有 $B_i$ 自身的系数有贡献。因此恒等式也覆盖 $d=0$。标量方程给出 $d(0)\ne0\Rightarrow d(t)\ne0$。等价地，$e^{4kt}d(t)^2$ 单调不减。

项目已有的三次迹函数估计给出 $W(t)$ 与 $M(t)$ 对整个正向轨道有界，因而 $|d(t)|$ 有界。对每个 $\varepsilon>0$ 和每个 $T\ge0$，必有 $t\ge T$ 使
$$
\mu\operatorname{tr}M(t)^{-1}\le k+\varepsilon,
\qquad M(t)\succeq\frac{\mu}{k+\varepsilon}I .
$$
否则 $t\ge T$ 时 $(\log |d|)'>2\varepsilon$，与体积有界矛盾。第二个不等式用到了 $M^{-1}\succ0$ 的每个特征值都至多等于其迹。

## 二、从任意晚的回访得到整个尾段的下界

令 $G=WW^\top,\ C=G-2\tau M^2$，取 $K\ge0$ 使 $C(0)\succeq-KI$。已有的恒等式给出
$$
C'+4C=4(1-2\tau)M^2\succeq0,
\qquad C(t)\succeq-Ke^{-4t}I .
$$
取 $0<b<\min\{\mu/(k+1),\tau\ell\}$，再取 $T$ 使 $Ke^{-4T}/b^2\le\tau$。由第一节，存在 $t_0\ge T$ 满足 $M(t_0)\succeq(\mu/(k+1))I\succ bI$。

在 $t\ge t_0$ 且 $M(t)\succeq bI$ 的任意连续区间上，用 $WAW^\top\succeq\ell G$ 得
$$
 \tau\dot M + M\succeq
 \ell\big(2\tau I-K e^{-4t} M^{-2}\big)
 \succeq \ell(2\tau-Ke^{-4t}/b^2)I
 \succeq\tau\ell I .
$$
从 $t_0$ 积分，$M(t)$ 的最小特征值至少为
$e^{-(t-t_0)/\tau}\lambda_{\min}(M(t_0))+(1-e^{-(t-t_0)/\tau})\tau\ell>b$。
若第一次接触 $b$ 发生在有限时刻，此式在该时刻仍严格大于 $b$，故整个尾段都满足下界。这一步也适用于 $\tau=1/2$。

对任意 $\eta>0$，再往后都有 $K e^{-4t}/b^2\le\eta$。从这个时刻重新积分，得
$\liminf_{t\to\infty}\lambda_{\min}(M(t))\ge\ell(2\tau-\eta)$。令 $\eta\downarrow0$ 即得命题。任意初始有限时段上，最小特征值因连续且处处正而有正下界。结合上界就得到正定相空间中的相对紧性。

对 $0<\tau<1/2$，还可以从 $t_0$ 以后的正下界直接推出**有限时间进入** $G\succeq2\tau M^2$。一旦 $M(t)\succeq bI$ 在尾段成立，$C'+4C\succeq4(1-2\tau)b^2I$，所以 $C$ 最终一致正定。端点处有精确公式 $C(t)=e^{-4t}C(0)$，上一段的证明也适用于 $C(0)$ 有负特征值的情形。

## 三、初值范围与收敛结论

$W\mapsto\det(WE)$ 是非零多项式，在 $W=E^\top$ 处取值为 1。因此其零集在 $W$ 空间中为 Lebesgue 零测集，与正定 $M(0)$ 的乘积也为零测集。这个零测判断也可以直接从一元多项式看出。在穿过任意 $W$ 的直线 $W+tE^\top$ 上，行列式等于 $\det(WE+tI)$，它是关于 $t$ 的首一多项式，每条这样的直线只有有限多个坏点。沿这些平行直线分解 Lebesgue 测度即得结论。

若仅有 $\operatorname{rank}(W(0)|_{\ker(A-\mu I)})=k$，可从同一特征空间重新选择 $E$ 使行列式非零，同一结论随之成立。

与项目的内部极限集逐谱分解、平衡点族的点收敛和非主平衡点的零测吸引域论证结合，在外部谱隙 $\lambda_k>\lambda_{k+1}$ 下，这个谱重数情形得到几乎处处收敛到主子空间的结论。单个初值满足行列式条件就能排除边界退化。选择主子空间还需排除非主平衡点的稳定集。例如上述 $A$ 在仅选择末两列的非主平衡点就有非零行列式。具有简单谱且 $k>1$ 时，不能选出本证明所需的同一特征值的 $k$ 个向量。

## 四、Lean 核验范围

项目使用 Lean 4.33.1 和官方的 `IsSolution`。下列源码按依赖顺序排列。

| 文件 | 本文使用的结果 |
|---|---|
| [HebbianGlobalBounds.lean](HebbianGlobalBounds.lean) | 已有的迹函数微分估计、锥进入和锥内反馈下界。 |
| [CodexHebbianUniformBounds.lean](CodexHebbianUniformBounds.lean) | 已有的权重迹全时间上界。 |
| [HebbianEigenvolume.lean](HebbianEigenvolume.lean) | 本次的体积方程、非零性的保持、任意晚的逆迹估计。 |
| [HebbianEigenvolumePersistence.lean](HebbianEigenvolumePersistence.lean) | 有限时间进入锥、例外初值零测、严格区间上对几乎所有初值成立的尾段下界。 |

Lean 中严格区间的证明将已有的锥进入定理平移到一个足够晚的回访时刻。此时缺陷的负部至多为 $Ke^{-4t_0}I$，而反馈矩阵有固定的正下界，两者给出定理所需的正裕量。文件中的 `tail_lower_bound` 给出了具体估计。存在 $T\ge0$，对所有 $t\ge T$ 都有
$$
M(t)\succeq 2\tau\ell\bigl(1-e^{-(t-T)/\tau}\bigr)I .
$$
这里 $\ell$ 可取 $A$ 的任意正谱下界。端点也已在 HebbianEndpointComparison.lean 和 HebbianClosedPersistence.lean 中通过 Lean 核验，闭区间定理名为 ae_eigenvolume_tail。详见[闭区间与一般初值的后续证明](HebbianClosedPersistence.md)。由内部紧性推出主子空间收敛，另需项目手稿 `HebbianSpectralPeeling.md` 和 `HebbianGlobalStability.md` 中的动力系统论证。

主形式化结论是 `ae_tail_lower_bound`。它在官方初值空间上取几乎处处，再量化所有满足给定初值的解。第一版核验的两个模块中有 10 个公开定理，均通过 Lean 4.33.1 的公理审计，仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。复核时，在已构建官方题目模块的项目环境中，按上表顺序编译四个源文件。

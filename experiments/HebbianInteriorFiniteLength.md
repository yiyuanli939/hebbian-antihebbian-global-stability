# 有正定裕度的轨道具有有限长度

**命题。** 设 `A` 实对称，固定 $0<\tau\le 1/2$。任取原方程的一个正半轴解。若存在 $T,b,B,R$，其中 $b>0$，使 $t\ge T$ 时
$bI\preceq M(t)\preceq BI$、$\|W(t)\|_F\le R$，则
$$
\int_T^\infty (\|\dot W\|_F^2+\|\dot M\|_F^2)^{1/2}\,dt <\infty .
$$
轨道收敛到一个正定内点平衡。证明容许重复特征值，只使用物理矩阵空间 $\mathbb R^{k\times n}\times\mathrm{Sym}(k)$ 的 Frobenius 内积。

**代数恒等式。** 记 $P=\dot W, Q=\dot M, D=WW^\top-M^2, S=WAW^\top$，并定义
$$
H_a=\tfrac12\operatorname{tr}(MS)-\tfrac12\operatorname{tr}(M^2 WW^\top)
 +\tfrac18\operatorname{tr}(M^4)-a\|D\|_F^2 .
$$
原方程给出 $MP=2(WA-MW)$、$S=M^3+\tau M Q M$。将它们代入 $PW^\top+WP^\top$，得到
$$
4D=2\tau(QM+MQ)-(PW^\top+WP^\top),\qquad
\dot D=-4D-(1-2\tau)(QM+MQ).
$$
因此在上述紧集上有 $\|D\|_F\le C(\|P\|_F+\|Q\|_F)$。以任意矩阵 $\delta W$ 和任意对称矩阵 $\delta M$ 微分多项式，再代入上述方程，得到准确的梯度公式
$$
\nabla_WH_a=\tfrac12 M^2P-4aDW,\qquad
\nabla_M H_a=\tfrac\tau2 M Q M+(2a-\tfrac12)(MD+DM).
$$
后一项为对称矩阵，故确实是对称反馈空间上的梯度。对每个固定 $a$ 存在常数 $C_a$，使整个尾段都满足
$$
\|\nabla H_a\|\le C_a \|(P,Q)\|.
\tag{1}
$$

**耗散界。** 令 $Z=QM+MQ$。由梯度公式或对 $H_0$ 的迹求导，
$$
\dot H_a=\tfrac12\|MP\|_F^2+\tfrac\tau2\operatorname{tr}(QMQM)
 +8a\|D\|_F^2+\big[2a(1-2\tau)-\tfrac12\big]\operatorname{tr}(ZD).
$$
其中 $\operatorname{tr}(QMQM)=\|M^{1/2}QM^{1/2}\|_F^2\ge b^2\|Q\|_F^2$。当 $\tau<1/2$，取 $a=1/[4(1-2\tau)]$，交叉项消失。当 $\tau=1/2$，任取 $8a>B^2/(\tau b^2)$。矩阵 Cauchy–Schwarz 和 Young 不等式给出
$$
\tfrac12|\operatorname{tr}(ZD)|\le B\|Q\|_F\|D\|_F
 \le \tfrac{\tau b^2}{4}\|Q\|_F^2+\tfrac{B^2}{\tau b^2}\|D\|_F^2.
$$
两种情形均有
$$
\dot H_a\ge c(\|P\|_F^2+\|Q\|_F^2),\qquad c>0 .
\tag{2}
$$
端点的 $a$ 可以依赖这条轨道的紧正定尾段，未要求整个相空间上存在统一的 $a$。

**有限长度。** 令 $x=(W,M)$。尾段在有限维紧集内，故 $H_a(x(t))\uparrow h<\infty$，聚点集 $\Omega$ 非空紧，且其中每点的 $H_a$ 值均为 $h$。若能量在有限时刻达到 $h$，式 (2) 使其后速度恒为零。其余情形 $e(t)=h-H_a(x(t))>0$。由于 $H_a$ 为实多项式，Łojasiewicz 梯度不等式在每个 $p\in\Omega$ 的邻域成立。以有限多个邻域覆盖 $\Omega$，令 $\theta<1$ 为相应指数的最大值。紧尾段最终进入这些邻域的并集，且 $e\le 1$。因此充分大的 $t$ 均有 $e^\theta\le C\|\nabla H_a(x(t))\|$。由 (1)–(2)，
$$
-\frac{d}{dt}e^{1-\theta}
=(1-\theta)e^{-\theta}\dot H_a
\ge \frac{(1-\theta)c}{C C_a}\,\|\dot x\|.
$$
积分即得有限长度。轨道为 Cauchy，故收敛。域内场连续，若极限处场非零，速度范数最终有正下界，与有限长度矛盾。$M\succeq bI$ 传至极限。

**与原命题的衔接。** 每个内点持久轨道均有唯一极限，故排除非主平衡只需局部鞍点困留集的零测性。设每个这样的平衡 $p$ 都有开球 $B(p,r_p)$，其中始终困留的初值集零测。用 $B(p,r_p/2)$ 的可数子族覆盖全部非主平衡点。任一收敛至非主平衡的轨道最终留在所选某个较大球内，故从某个非负整数时刻开始属于该球的零测困留集。取时间逆像并作可数并即得零测。在独立坐标中，时间逆像的零测保持可直接用 `HebbianPhysicalPullback.lean` 的有界区局部 Lipschitz 反向估计。此推论仍需正定紧尾段和非主平衡局部困留集的零测证明。

**核验边界。** `HebbianQuarticLyapunov.lean` 已给出 $H_0$ 沿流的迹恒等式和严格参数的耗散恒等式。本文件给出端点吸收、全梯度估计、有限长度的书面证明。使用的有限维实解析梯度不等式见 P.-A. Absil、K. Kurdyka, *On the stable equilibrium points of gradient systems*, Systems & Control Letters 55 (2006), Lemma 4。[作者版第 5 页](https://people.montefiore.uliege.be/absil/Publi/stable_minima_SCL0505/stable_minima10.pdf#page=5)

## 用谱投影直接得到指数收敛

以下是独立于解析梯度不等式的证明。它在上述假设下进一步给出 $\|x(t)-x_*\|\le C e^{-\sigma t}$，其中 $C,\sigma>0$ 可依赖于固定参数及紧尾段。全程使用固定有限维范数，算子范数与 Frobenius 范数的等价常数吸收到估计常数中。

**从近似平衡修正到真平衡。** 令 $s=(\|P\|_F^2+\|Q\|_F^2)^{1/2}$。下面的 $O(s)$ 在给定紧集上对所有充分小的 $s$ 一致。令 $E=M^{-1}W$，已证
$$
EE^\top-I=M^{-1}DM^{-1}=O(s),\qquad EA-ME=P/2.
$$
故 $U=(EE^\top)^{-1/2}E$ 存在，$UU^\top=I$，$U-E=O(s)$；最后一点直接来自在 $[1/2,3/2]$ 上 $|t^{-1/2}-1|\le C|t-1|$ 及正交对角化。得到
$$
UA-MU=O(s),\qquad T=U^\top U,\quad [A,T]=O(s).
$$
第二式由 $(UA-MU)^\top U-U^\top(UA-MU)=AT-TA$ 得到。

设 $A=\sum_j\lambda_j\Pi_j$ 为按不同实特征值的谱分解。对 $i\ne j$，有
$(\lambda_i-\lambda_j)\Pi_iT\Pi_j=\Pi_i[A,T]\Pi_j$。所以 $H=\sum_j\Pi_jT\Pi_j$ 与 $A$ 交换，且 $\|H-T\|_{\rm op}=O(s)$；当仅有一个谱块时 $H=T$。令 $\epsilon=\|H-T\|_{\rm op}<1/4$，$J$ 为 $H$ 在 $(1/2,\infty)$ 上的谱投影。由对称矩阵特征值的极小极大原理，$H$ 的有序特征值与 $T$ 的逐个相差至多 $\epsilon$。$T$ 为秩 $k$ 的正交投影，故 $J$ 同秩、与 $A$ 可交换，并且 $\|J-T\|_{\rm op}\le \|J-H\|_{\rm op}+\epsilon\le2\epsilon$。

令 $U_0=(UJU^\top)^{-1/2}UJ$。由 $UT=U$ 有 $UJU^\top=I+O(s)$ 正定，且 $U_0-U=O(s)$。直接相乘得 $U_0U_0^\top=I$。$U_0$ 的行空间在 $\operatorname{im}J$ 内，两者维数均为 $k$，故 $U_0^\top U_0=J$。定义
$$
M_0=U_0 A U_0^\top,\qquad W_0=M_0U_0.
$$
$M-UAU^\top=O(s)$，因此 $M-M_0=O(s)$ 且 $W-W_0=O(s)$。当 $s$ 足够小时，$M_0\succeq bI/2$。从 $AJ=JA$ 推出 $U_0A=M_0U_0$；连同 $U_0U_0^\top=I$，这两式代入原方程即得 $(W_0,M_0)$ 是精确平衡。这样对每个速度较小的物理状态都得到一个距离 $O(s)$ 的真平衡 $y$。无需这些平衡随状态连续选择。

**能量差控制速度。** 式 (2) 和有界性给出 $\int_T^\infty s(t)^2\,dt<\infty$。场及其一阶导数在紧集上有界，$x'=X(x)$ 有界，故沿轨道 $s(t)$ 一致连续。若 $s$ 不趋于零，可抽出无穷多个互不相交、长度一致且 $s$ 有一致正下界的区间，矛盾。因此对所有充分大 $t$ 都可作上述修正，记所得平衡为 $y_t$。

在每个修正平衡 $y=(W_0,M_0)$ 上 $D=0$，$H_a(y)=\operatorname{tr}(M_0^4)/8$。$M_0$ 是 $A$ 在 $\operatorname{im}J$ 上的正交坐标表示，因此这些值属于有限集合
$$
\left\{\tfrac18\sum_j m_j\lambda_j^4 : m_j\in\{0,\ldots,\operatorname{rank}\Pi_j\},\ \sum_j m_j=k\right\}.
$$
由于 $\|x(t)-y_t\|\to0$ 且 $H_a(x(t))\to h$，$H_a(y_t)$ 最终精确等于 $h$。在 $y_t$ 处，上文两条梯度恒等式给出 $\nabla H_a(y_t)=0$。该多项式的 Hessian 在包含所有相关线段的有界闭球上一致有界，故 Taylor 公式给出常数 $K>0$ 满足
$$
0\le e(t)=h-H_a(x(t))\le K\|X(x(t))\|^2 .
$$
综合式 (2)，$e'\le -(c/K)e$。若 $e>0$，还得到
$$
-(\sqrt e)'=\dot H_a/(2\sqrt e)\ge (c/(2\sqrt K))\|\dot x\|.
$$
积分得到尾段长度 $\int_t^\infty\|\dot x(u)\|\,du\le (2\sqrt K/c)\sqrt{e(t)}=O(e^{-ct/(2K)})$。若 $e$ 在有限时刻变为零，从该时刻起轨道恒定，同一结论成立。

**新增形式核验。** `HebbianEnergyLength.lean` 的 `finite_length_of_square_gap` 在实 Banach 空间上把平方能差及耗散界转成任意单调时间分割的总折线长度上界，并给出到极限点的距离界。证明采用 $\sqrt{e(t)+e^{-t}}$ 以涵盖能量差有限时达到零的情形。`energy_decay` 核验 $e(t)\le e(T)\exp[-(c/K)(t-T)]$。两项均通过 Lean 4.33.1 严格编译及三项标准公理审计。上文矩阵修正至精确平衡的定量估计和原场的紧集强耗散界仍需接入这些通用定理。

**框架修正的形式核验。** `HebbianFrameCorrection.lean` 已核验全秩行框架的极归一化误差 $\|U-E\|_F\le\|EE^\top-I\|_F$、把邻近的正交投影 $J$ 提升为行正交框架 $V$ 且 $V^\top V=J$、从约化框架构造真平衡及 $W,M$ 的两项误差估计。`HebbianRoundingBound.lean` 已核验任意实对称输入（含重谱）存在 $\gamma>0$，使每个正交投影 $T$ 都能选择与 $A$ 可交换的正交投影 $J$，并满足 $\gamma\|J-T\|_F\le (3+4\|T\|_F)\|AT-TA\|_F$。其 `repair_normalized_frame` 把该定理与框架提升及平衡构造直接相接。两模块合计 11 个导出定理均通过严格编译及三项标准公理审计。

**实际方程的核验入口。** `HebbianFrameResidual.normalized_physical_frame` 使用两项真实右端构造初步正交框架。`HebbianCompactRepair.nearby_equilibrium` 将两项真实速度之和记作 $s$，在固定 $\|M\|_F,\|M^{-1}\|_F,\|W\|_F\le B$ 的盒上，给出统一 $\epsilon,C>0$；若 $s<\epsilon$，存在正定真平衡 $y$ 且 $\|x-y\|\le Cs$。`HebbianEnergyTaylor.physical_equilibrium_remainder` 则对同一多项式 $H_a$，以两个官方右端消失为假设，给出每个固定球上的统一估计 $|H_a(x)-\operatorname{tr}(M_y^4)/8|\le L_R\|x-y\|^2$。这两个入口均已严格编译并通过标准公理审计。

**内点单点收敛的完整 Lean 证书。** `HebbianPhysicalEnergyGap.approximation_by_levels` 已从真实右端小时的误差控制推出点对固定有限谱能级集的二次逼近。`HebbianCompactDissipation.strong_dissipation_state` 在 $0<\tau\le1/2$ 对真正的 `IsSolution` 给出盒上的统一强耗散，允许端点有非零初始缺陷。`HebbianCompactPointLimit.compact_interior_point_limit` 因而仅需正定紧尾段，即输出单点收敛与极限的正定性、两项平衡方程。`HebbianCertifiedInterior.interior_convergence` 已证明归约文件中完整的 `ClaudeHebbianEndgame.InteriorConvergence` 契约，由最终正定下界自动建立紧尾段。以上入口和所引紧尾段转换均通过 Lean 4.33.1 严格编译并审计至三项标准公理。该契约仍是全题的内点部分；排除一般塌缩初值与非主极限的零测性各有独立义务。

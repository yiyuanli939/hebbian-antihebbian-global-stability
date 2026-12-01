# 固定初始反馈的体积给出所有参数的持久性

给定整数 $1\le k<n$、实对称正定 $A\in\mathbb R^{n\times n}$、$0<\tau\le 1/2$。写 $\ell=\lambda_{\min}(A)>0$、$d=kn$，所有矩阵内积均为 Frobenius 内积。初值空间用 $W_0$ 的所有条目和 $M_0$ 的独立上三角条目。下面的持久性证明不使用外侧谱隙。最后的平衡选择才使用谱隙。

完整的单文件 Lean 证明已通过上游正式检查器，所用公理为 `propext`、`Classical.choice`、`Quot.sound`。[单文件证明](../open-math-agents/proofs/aist-hebbian-antihebbian-global-stability.lean)；[验收记录](HebbianOfficialAcceptance.json)。

## 一、同一初始反馈切片上的单射

原方程为 $\dot W=2(FA-W),\ \tau\dot M=FAF^\top-M,\ F=M^{-1}W$。对任意两条解，用 $X,Y,D$ 分别记 $W,M,F$ 的第二条减第一条，横线记算术平均。由乘积的极化恒等式，
$$
X=\bar M D+Y\bar F,\qquad
\Delta(FAF^\top)=D A\bar F^\top+\bar F A D^\top .
$$
令 $E=\|X\|_F^2-\tau\|Y\|_F^2$。两项混合内积都是 $4\langle Y\bar F,DA\rangle_F$，在相减时消掉。于是
$$
E'+4E=4\operatorname{tr}(\bar M D A D^\top)+2(1-2\tau)\|Y\|_F^2\ge0.
$$
若两个初始反馈相同，则 $\|X(t)\|_F^2\ge e^{-4t}\|X(0)\|_F^2$。因此记住初始反馈的映射 $\Psi_t(W_0,u_0)=(W(t),u_0)$ 在任一有真解的有限窗初值域上单射。这里 $M_0=\mathrm{symOf}(u_0)$。

## 二、条件 Jacobian 的增长

在一条解上，只改变 $W_0$。记相应的线性响应为 $X,Y$，即从初始矩形扰动空间 $V=\mathbb R^{k\times n}$ 到当前权重、反馈扰动空间的映射。此处的 $Y$ 输出完整对称矩阵，两个相同的非对角条目都参与输出的 Frobenius 范数。初值是 $X(0)=I_V,Y(0)=0$。令
$$
G=X^*X-\tau Y^*Y .
$$
对每个 $v\in V$，记 $D_v=M^{-1}(Xv-(Yv)F)$。一阶变分方程与第一节的差分方程形式相同，只要把平均量换成基轨道上的值，故
$$
\langle v,(G'+4G)v\rangle
=4\operatorname{tr}(M D_v A D_v^\top)+2(1-2\tau)\|Yv\|_F^2.
$$
从 $G(0)=I$ 得 $G\succeq e^{-4t}I$。由 $X^*X\succeq G$ 可知 $X$ 可逆，且 $XG^{-1}X^*\succeq I$。

在当前时刻取 $\Pi$ 为 $F$ 的核上的正交投影，令 $B(H)=M^{-1/2}H\Pi$。由于 $F\Pi=0$，
$$
\operatorname{tr}(M D_v A D_v^\top)
\ \ge\ \ell\|M^{1/2} D_v\Pi\|_F^2
\ =\ \ell\|BXv\|_F^2 .
$$
对每一时刻分别选择投影就足够，推导中没有对投影求导。左乘 $G^{-1}$ 后取迹，利用正定矩阵与半正定矩阵之积的迹非负，得到
$$
\begin{aligned}
(\log\det G)'+4d
&\ge 4\ell\operatorname{tr}(BXG^{-1}X^*B^*)\\
&\ge 4\ell\operatorname{tr}(B^*B)
=4\ell\operatorname{rank}(\Pi)\operatorname{tr}(M^{-1})
\ge 4\ell(n-k)\operatorname{tr}(M^{-1}).
\end{aligned}
$$
中间的等号可以在矩形矩阵单位 $e_ie_j^\top$ 上逐项验证。由 $\det G\le(\det X)^2$ 及 $G(0)=I$，
$$
|\det D\Psi_t|=|\det X(t)|
\ge\exp\!\left[-2dt+2\ell(n-k)\int_0^t\operatorname{tr}(M(s)^{-1})\,ds\right].
$$
第一个等号使用 $D\Psi_t$ 的分块上三角形状，右下角是初始上三角反馈坐标上的恒等映射。

## 三、没有正下界的轨道必须引起体积发散

记 $u(t)=\lambda_{\min}M(t)$，$C=WW^\top-2\tau M^2$。直接求导得 $C'+4C=4(1-2\tau)M^2$，故有 $K>0$ 使 $C(t)\succeq-Ke^{-4t}I$。对最小特征空间内每个单位向量，原方程给出相同的标量下界，在 $u$ 几乎处处可导的时刻有
$$
\tau u'\ge \ell(2\tau-Ke^{-4t}/u^2)-u .
$$
重根时可用整个最小特征空间上的压缩取最小 Rayleigh 商。取 $b(t)=\sqrt{K/\tau}\,e^{-2t}$。在 $u\ge b$ 上有 $\tau u'\ge\tau\ell-u$。充分晚时 $b<\tau\ell/2$，在接触点，右边给出的 $\tau(u-b)'$ 下界严格为正。该下界关于 $(t,u)$ 连续，因此在接触点的小邻域内 $(u-b)'>0$ 几乎处处。$u-b$ 局部绝对连续，故在这个邻域内严格递增。一旦越过就保持在上方，标量比较给出 $\liminf u\ge\tau\ell$。否则 $u(t)\le b(t)$ 在整个晚尾段成立。因而没有最终正下界时 $\operatorname{tr}M^{-1}(t)\ge c e^{2t}$ 在晚尾段成立，第二节行列式沿整数时刻趋于无穷。无需判定还剩多少个大特征值。这个二择和相应的积分发散有独立 Lean 证明。[HebbianConditionalEscape.lean](HebbianConditionalEscape.lean)

## 四、一个零测集同时排除所有失败解

对每个整数 $m\ge1$，令 $U_m$ 为真局部流存在到 $m$ 的开域。定义 $g_{m,R}$ 在 $U_m$ 内、$\|W(m)\|\le R,\|u_0\|\le R$ 时等于 $|\det D\Psi_m|$，其余为零。有限时流光滑，$g_{m,R}$ 可测。由第一节的单射性和换元公式，
$$
\int g_{m,R}\,dW_0\,du_0
\le \mathrm{vol}\{(W,u):\|W\|\le R,\|u\|\le R\}<\infty .
$$
右端独立于 $m$。Fatou 引理说明 $Z_R=\{\liminf_m g_{m,R}=\infty\}$ 为零测集。每条原方程的解都满足权重有界。这个逐轨道估计已由原能量的不等式核验。对任何失败的全局解，取一个整数 $R$ 超过其权重上界和初始反馈范数，第三节就给出初值属于 $Z_R$。于是同一个 $Z=\bigcup_{R\in\mathbb N}Z_R$ 覆盖所有失败初值，无需为每个初值测度可测地选择一条解。用闭管截断产生可测的有限窗域并在其中换元也得到同一结论。[有限窗真解](HebbianPhysicalWindow.lean)；[截尾测度推导](HebbianConditionalVolumeMeasureAudit.md)

这就给出了 $0<\tau\le1/2$ 的纸面持久性证明。由已核验的内点单点收敛和非主平衡零测定理，对 $\lambda_k(A)>\lambda_{k+1}(A)$，几乎所有合法初值处的每条解收敛到某个单一的正定主平衡。该点可以依赖初值；其滤波行组成主空间的正交标架。固定版本的上游正式检查器已经对完整原声明返回 **ACCEPTED**。[核验回执](HebbianOfficialAcceptance.json)。[内点及主空间装配](HebbianCertifiedSaddles.lean)

**证明来源与复核。** 原猜想由 D. Lipshutz 与 R. J. Lipshutz 提出。项目沿用了 @pix3l-p33p3r 的缺陷矩阵恒等式。Gemini 的全局界与锥进入估计、Codex 的内点单点收敛与条件体积估计、Claude 的平衡终局与装配接口均可在项目记录中核对。独立审阅逐式复算了两解交叉项、核投影的迹、有限窗导数和初值测度的量词。

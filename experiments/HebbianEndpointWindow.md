# 两输出 Hebbian/PCA 网络在一个固定时间尺度区间上的几乎处处收敛

2026-12-01 · 书面证明。模型为 Lipshutz 与 Lipshutz 的连续时间 Hebbian/anti-Hebbian 主子空间网络。本文给出局部参数区间和一个显式算例。参考原文 [§§2–3, 7](https://arxiv.org/html/2601.13170v1)。

**定理。** 固定 $2=k<n$、正定协方差 $A$，并假设降序特征值满足 $\lambda_2>\lambda_3$。存在 $\varepsilon(A)>0$，使每个 $\tau\in[1/2-\varepsilon(A),1/2]$ 对几乎所有初值 $(W_0,M_0)$、$M_0\succ0$ 都有如下性质：$(W(t),M(t))$ 收敛到一对具体权重，极限滤波器 $M_*^{-1}W_*$ 的行正交归一，并张成 $A$ 的主二维特征子空间。零测例外集可以依赖于 $\tau$。本文没有给出整个参数区间共用的零测集。

对任意这样的 $A$，可显式取 $\varepsilon(A)=(\lambda_{\min}(A)/\lambda_{\max}(A))^4/10^6$。

**显式算例。** 若 $A=\operatorname{diag}(5,4,1)$，可取 $\varepsilon=1/40000$，即 $19999/40000\le\tau\le1/2$。这给出一个保守的充分区间。它的宽度来自统一误差估计，没有用数值轨迹估计分岔位置。

## 1. 所有维数的边界二分

写 $F=M^{-1}W$、$\ell=\lambda_{\min}(A)>0$。原方程为
$$
W'=2(FA-W),\qquad \tau M'=FAF^\top-M.
$$
对所有正定初值和正参数，原文 Theorem 1 保证解对所有正时间存在且 $M(t)$ 始终正定。由乘法求导（或配套的 HebbianCone.lean 中的恒等式），$C=WW^\top-2\tau M^2$ 满足
$$ C'+4C=4(1-2\tau)M^2. $$
对 $0<\tau\le1/2$，$C(t)\succeq-K_0e^{-4t}I$，其中 $K_0=\max(0,-\lambda_{\min}(C(0)))$。

令 $m(t)$ 为 $M(t)$ 的任意一个有序特征值。它局部 Lipschitz。在其相应特征空间内的任一单位向量 $v$ 上，
$$
\tau v^\top M'v\ge\ell\,v^\top WW^\top v/m^2-m
\ge\ell(2\tau-K_0e^{-4t}/m^2)-m .
$$
这个估计对整个特征空间成立，因此在特征值可微的几乎所有时刻也适用于 $\tau m'$，包括沿重根分支的可微时刻。这里使用对称矩阵的一阶特征值扰动公式：重根的一阶分裂速度为 $M'$ 在其特征空间上的压缩的特征值。

若 $K_0>0$，取 $h(t)=\sqrt{K_0/\tau}\,e^{-2t}$。在 $m\ge h$ 的区域，$\tau m'+m\ge\tau\ell$。取足够大的 $T$ 使 $h(T)<\tau\ell$。一旦在某个 $s\ge T$ 有 $m(s)>h(s)$，在首次回到边界之前积分得
$$ m(t)\ge\tau\ell+(m(s)-\tau\ell)e^{-(t-s)/\tau}
\ge\min(m(s),\tau\ell)>h(s)\ge h(t). $$
连续性排除了该首次回到边界的时刻。于是 $\liminf m\ge\tau\ell$。回代上一条含 $m^{-2}$ 的微分不等式，误差趋零，再积分即得 $\liminf m\ge2\tau\ell$。若从未严格越过 $h$，则在整条尾段 $m(t)\le h(t)$。$K_0=0$ 时直接积分。综上，每个有序特征值都满足二者之一：
$$
m(t)=O(e^{-2t})\quad\text{或}\quad\liminf_{t\to\infty}m(t)\ge2\tau\ell .
$$
这一步排除了特征值反复逼近零、同时又无限次回到一个固定正值以上的轨迹。

## 2. 为什么正定内部的分析对几乎所有两输出初值有效

当 $k=2$、$0<\tau<1/2$ 时，配套的 **HebbianCollapseTwoOutputs.md** 给出了上面快衰减分支的吸引域为零测集的完整论证，允许重特征值。证明先排除两个反馈特征值共同坍缩的非零轨迹。若仅较小特征值 $m$ 坍缩，则在反馈特征坐标中将对应权重行写成 $m f$，以 $ds=dt/m$ 换时。剩下一行的方向在输入的某个特征空间内有极限；在重特征空间内，方向的转速受可积的 $O(e^{-2t})$ 扰动控制。在延拓到 $m=0$ 的光滑系统中，每个可能极限都有 $n-1$ 个膨胀方向。局部中心稳定流形定理与对极限方向的有限开覆盖给出零测结论。该证明依赖标准的中心稳定流形定理；一个明确版本见 [Lee 等，Theorem 7](https://proceedings.mlr.press/v49/lee16.pdf)。端点 $\tau=1/2$ 直接采用原文 Theorem 1 给出的几乎处处趋向主平衡点集合结论，再用第 5 节升级到单点收敛。

下文的内部动力学估计对任意 $k$ 有效。如果只知道轨迹留在正定内部但其闭包会碰到奇异边界，则不能直接使用这些估计。对两输出情形，第 1 节和本节合起来解决了这个问题。

## 3. 统一的紧性和一个包含反馈变量的 Lyapunov 函数

记 $a=\|A\|_{\rm op}$，$G=WW^\top$。取 $\tau\in[1/4,1/2]$。势函数
$$ H=\operatorname{tr}G-2\tau\operatorname{tr}M^2+\frac{2\tau}{3a}\operatorname{tr}M^3 $$
满足
$$ H'+2H\le(4-4\tau)\operatorname{tr}M^2-(2-4\tau/3)\operatorname{tr}M^3/a . $$
右侧有统一上界，且 $H$ 对 $\operatorname{tr}G$ 和 $\|M\|$ 一致强制有界。这给出与初值无关的渐近上界。配合第 1 节，任一非坍缩轨迹的 $\omega$-极限集都是正定区域中的紧集。由紧性和流的不变性，其中每一点都处在一条留在该极限集里的完整轨道上。这些轨道都满足 $G\succeq2\tau M^2$（将第 1 节的恒等式从过去无穷积分）和 $M\succeq 2\tau\ell I$（对 $\tau M'+M\succeq2\tau\ell I$ 同样积分）。因此所有这样的极限集都落在一个与初值无关的紧区域里，$M$ 和 $G^{1/2}$ 都有统一正下界。取稍宽的正定邻域，每条相应轨迹最终停留其中；进入时间可依赖初值。

为免混淆，下文矩阵范数若没有下标均为 Frobenius 范数。定义
$$
B=G^{1/2},\quad U=B^{-1}W,\quad P=U^\top U,\quad S=UAU^\top,\quad K=UA(I-P),\quad
R=M-S,\quad D=G-M^2 .
$$
$UU^\top=I$。写 $q=\|K\|,\ r=\|R\|,\ z=\|D\|$ 及 $J=\operatorname{tr}S$，考虑
$$ L=J-\alpha r^2/2-\beta z^2/2 . $$
下面先确定误差项对 $z$ 的依赖，再选取 $\alpha,\beta$。这保留了 $M$ 和权重的行内积信息。

设 $m=\lambda_{\min}(M)$，$b=\lambda_{\min}(B)$，$E=B-M$。Sylvester 方程 $BE+EM=D$ 给出 $\|E\|\le z/(b+m)$，可在左右各自的正交特征基中逐项验证。由 $W=BU$ 的导数，
$$
U'=\Omega U+2B^{-1}M^{-1}BK,\qquad
B\Omega+\Omega B=2(M^{-1}BS-SBM^{-1}),\quad \Omega=U'U^\top=-\Omega^\top .
$$
用 $M^{-1}B=I+M^{-1}E$，得 $\|\Omega\|\le 2a\|E\|/(bm)$。再用 $B^{-1}M^{-1}B-M^{-1}=B^{-1}[M^{-1},E]$，有水平项误差至多 $4a\|E\|/(bm)$。它与 $\Omega U$ 正交。于是
$$ \|U'-2M^{-1}K\|\le C_U z,\qquad C_U=\frac{\sqrt{20}\,a}{bm(b+m)}. $$
写 $X=M^{-1}B$，则 $FAF^\top=XSX^\top$。展开 $(X-I)SX^\top+S(X^\top-I)$，得到
$$
\|FAF^\top-S\|\le C_M z,\qquad C_M=\frac{a(1+\|B\|_{\rm op}/m)}{m(b+m)}.
$$

因为 $J'=2\langle K,U'\rangle_F$，在上述统一区域有
$$
\begin{aligned}
J'&\ge 4q^2/\|M\|_{\rm op}-2C_Uqz,\\
\|S'\|&\le 4q^2/m+2aC_Uz,\qquad
\|M'+R/\tau\|\le C_Mz/\tau,\\
D'&=-4D+(2\tau-1)(M'M+MM').
\end{aligned}
$$
第二行利用 $K A U^\top=KK^\top$。这些估计给出具有统一常数的三条标量不等式，其形式为
$$
J'\ge c q^2-Cqz,\quad
(r^2/2)'\le-c_1 r^2+C_1 r q^2+C_2rz,\quad
(z^2/2)'\le-(4-C_3\delta)z^2+C_4\delta rz,\quad \delta=1-2\tau .
$$
在 $r$ 有上界时先选小的 $\alpha>0$，使 $\alpha C_1r\le c/4$。用 Young 不等式把 $Cqz$ 和 $\alpha C_2rz$ 分别吸收到 $cq^2/4$、$\alpha c_1r^2/4$ 及一个固定倍数的 $z^2$。选足够大的固定 $\beta$ 抵消后者。最后将 $\delta$ 限得充分小，使 $\beta\delta C_3z^2$ 和 $\beta\delta C_4rz$ 也能吸收。因此存在 $\eta>0$ 使
$$ L'\ge\eta(q^2+r^2+z^2) $$
在上述共同邻域内成立。所有常数由 $A,k$ 和统一区域决定，和初值无关。这给出固定的参数邻域。

### 对任意两输出协方差矩阵的显式区间

设 $\rho=\ell/a\in(0,1]$。同时把 $A,W,M$ 除以 $a$ 后，微分方程和时间变量保持原形，可以按 $a=1$、$\ell=\rho$ 计算。对 $k=2$ 和 $1/4\le\tau\le1/2$，上面的势函数给出
$$
H'+2H\le\sum_{i=1}^2(3m_i^2-4m_i^3/3)\le9/2.
$$
单项三次式的最大值为 $9/4$，$-2\tau m_i^2+2\tau m_i^3/3\ge-4/3$。故在完整有界极限轨道上 $H\le9/4$，$\operatorname{tr}G\le59/12$。再由 $G\succeq2\tau M^2$，有 $\|M\|\le\sqrt{59/6}$、$\|B\|\le\sqrt{59/12}$。下界为 $m\ge\rho/2$、$b\ge\rho/(2\sqrt2)$。因此对每条非坍缩轨迹，整条尾段可用 $m,b>\rho/4$、$\|M\|,\|B\|<4$、$r<4+\sqrt2<6$。

代入上面的误差估计得 $C_U<144\rho^{-3}$、$C_M\le136\rho^{-3}$，以及
$$
\begin{aligned}
J'&\ge q^2-288\rho^{-3}qz,\\
(r^2/2)'&\le-2r^2+832\rho^{-3}rz+16\rho^{-1}rq^2,\\
(z^2/2)'&\le-(4-4352\delta\rho^{-3})z^2+32\delta rz .
\end{aligned}
$$
取 $\alpha=\rho/400$、$\beta=30000\rho^{-6}$，并要求 $\delta=1-2\tau\le\rho^4/500000$。此时 $4352\delta\rho^{-3}<1$，$rq^2$ 项的代价至多 $0.24q^2$，$rz$ 的总系数至多 $(2.08+1.92)\rho^{-2}$。平方配方给出
$$
288\rho^{-3}qz\le q^2/4+82944\rho^{-6}z^2,\qquad
4\rho^{-2}rz\le\alpha r^2+1600\rho^{-5}z^2 .
$$
因为 $\rho\le1$，得到
$$ L'\ge 0.51q^2+\alpha r^2+5456\rho^{-6}z^2 . $$
这就给出适用于任意两输出正定协方差矩阵的充分宽度 $\varepsilon(A)=\rho^4/10^6$。谱隙 $\lambda_2>\lambda_3$ 在识别唯一主二维子空间时使用。区间宽度只需最大与最小特征值。对于具体谱可以保留更紧的常数，如下一节所示。

## 4. 对谱 $(5,4,1)$ 作有理常数核验

第 3 节在 $\tau\in[1/4,1/2]$ 给出
$$ H'+2H\le\sum_{i=1}^2(3m_i^2-4m_i^3/15)\le225/2 . $$
每项的最大值为 $225/4$。在完整有界轨道上 $H\le225/4$。每个反馈特征值对 $H$ 的贡献至少为 $-100/3$，故 $\operatorname{tr}G\le1475/12<123$。

从这里取 $\tau\ge0.49$。在任一正定紧极限集上，$m\ge0.98$，$b\ge0.98^{3/2}>0.95$，$\|B\|,\|M\|<12$。因有余量，相关轨迹的整条尾段可用 $m,b>0.95$、$\|M\|,\|B\|<12$。于是 $C_U<14$，$C_M<38$，$C_M/\tau<78$，$r<12+5\sqrt2<20$。特别地，这些放宽后的数值在尾段仍成立。将它们代入导数公式得
$$
\begin{aligned}
J'&\ge q^2/3-28qz,\\
(r^2/2)'&\le-2r^2+218rz+5rq^2,\\
(z^2/2)'&\le-(4-1872\delta)z^2+50\delta rz.
\end{aligned}
$$
选 $\alpha=1/1000,\ \beta=1000,\ 0\le\delta\le1/20000$。$rz$ 的总系数至多 $2.718$，$qz$ 的总系数至多 $28$。取
$$
28qz\le0.14q^2+1400z^2,\qquad 2.718rz\le0.001r^2+1847z^2 .
$$
由于 $1000(4-1872/20000)=3906.4$，得到
$$ L'\ge (7/75)q^2+0.001r^2+659.4z^2 . $$
由 $\delta=1-2\tau$ 即得开头宣称的显式闭区间。

## 5. 从耗散到几乎处处的权重极限

在每条非坍缩轨迹的尾段，$L$ 有界，且上式给出 $q^2+r^2+z^2$ 的时间积分有限。向量场和所用函数在尾段紧闭包上的导数有界，故此非负函数一致连续并趋零。每个极限点因此满足 $D=R=K=0$。$D=0$ 意味着 $B=M,F=U$，$R=0$ 给出 $M=FAF^\top$，$K=0$ 给出行空间对 $A$ 不变。这三式合起来正好说明该点是一个平衡点。

为说明测度与点收敛步骤，把 $A$ 在某个平衡点的选中与未选输入方向上写成 $\operatorname{diag}(\Lambda,\Gamma)$。利用输出正交对称，可在 $W=[\Lambda,0],M=\Lambda$ 计算。端点处局部坐标 $(D,U,M)$ 光滑可逆：从 $W=(M^2+D)^{1/2}U$ 重建原权重。$D'=-4D$ 形成三角线性系统的一块。在 $D=0$ 上，令 $\delta U=[O,Y]$，$O^\top=-O$，$\delta M=H_1$，则
$$
O'=0,\qquad
Y_{ij}'=2(\gamma_j/\lambda_i-1)Y_{ij},\qquad
H_1'=2([O,\Lambda]-H_1).
$$
端点附近由连续性可保留横向双曲性。为了**显式区间**不再被一个未知邻域缩短，下面也给出全区间的检查。

对 $0<\tau\le1/2$，置 $\delta W=[X,Z_1]$, $\delta M=Y_1$, $V=\Lambda^{-1}(X-Y_1)$, $T=V+V^\top$, $N=Y_1-V\Lambda-\Lambda V^\top$, $h=1/\tau-2\ge0$。线性化的原方程先给出 $X'=2(V\Lambda-X)$、$Y_1'=-N/\tau$；进而
$$
V'=-2T+h\Lambda^{-1}N,\qquad
Z_{1,ij}'=2(\gamma_j/\lambda_i-1)Z_{1,ij}.
$$
各个对称坐标对 $(T_{ij},N_{ij})$ 的系统矩阵为
$$
\begin{pmatrix}-4 & h(\lambda_i^{-1}+\lambda_j^{-1})\\
2(\lambda_i+\lambda_j)&-1/\tau-h(\lambda_i/\lambda_j+\lambda_j/\lambda_i)\end{pmatrix}.
$$
其迹严格负，行列式为 $4/\tau+2h(\lambda_i/\lambda_j+\lambda_j/\lambda_i-2)>0$。剩余的零方向恰是输出基的旋转以及在同一输入特征空间中改变所选子空间。这些零方向没有 Jordan 块：$(T,N)$ 稳定，$\operatorname{skew} V$ 只由 $(T,N)$ 驱动，且 $Z_1$ 独立对角。故对每种谱占用数，对应的紧平衡态流形都正规双曲。它可表为在各特征空间中选取固定维子空间、再给它们的直和选取一个正交标架的紧光滑流形。

每个非主平衡态族都漏选了某个比已选特征值更大的方向，故至少有一个正的 $Z_1$ 指数。它的稳定流形有正余维，从而是零测集；整个吸引域含于局部稳定流形在各整数时刻的逆像的可数并中。有限多个平衡态族有正间距，$\omega$-极限集的连通性保证每条有界内点轨迹最终趋近其中一族。这里“内点轨迹”指上文已证明具有紧的内部尾段且耗散趋零的轨迹。用全程正向留在薄管内的稳定叶分解，每条接近平衡族的轨迹趋向该族中的一个点，因为族上的流恒等。这一标准结论也可由主平衡态附近的极分解直接得到，见 HebbianPointLimit.md。稳定流形和叶分解所用的标准定理见 [Hirsch, Pugh & Shub, Invariant manifolds](https://doi.org/10.1007/BFb0092042)。

去掉边界退化和错误平衡态的两类零测集，所余初值均收敛到单一主平衡态。证毕。

**核验范围。** 能量误差估计、边界零测证明和稳定流形步骤是书面数学证明。配套 Lean 文件覆盖若干代数或标量微分引理。项目的完整 Lean 目标仍然开放，尤其是尚无一般固定 $0<\tau<1/2$ 的全局吸引结论。

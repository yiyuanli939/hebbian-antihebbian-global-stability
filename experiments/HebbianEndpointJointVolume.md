# 端点的全空间体积证明

设 $1\le k<n$，$A=A^\top\succeq\ell I$，$\ell>0$，取 $\tau=1/2$。在 $W$ 的全部条目与 $M\succ0$ 的独立对称条目组成的空间中，几乎所有初值满足
$$
\liminf_{t\to\infty}\lambda_{\min}M(t)\ge\ell.
$$
本段无需外侧谱隙。与内部极限集、非主平衡零测及单点选择的论证结合，即得到主稿的端点结论。

## 原方程给出的体积密度

令 $s=e^{2t}\ge1, R=sW, N=sM, F=N^{-1}R, Q=FAF^\top$。以 $s$ 为时间，$R'=FA, N'=Q$。对称矩阵 $C=RR^\top-N^2$ 守恒，因为两项的导数都是 $QN+NQ$。故
$$
G:=FF^\top=I+N^{-1}CN^{-1}.
$$
$N\succeq N(1)\succ0$，于是 $F,Q$ 都有界，流对正时间完备；其界在每个紧初值集上可取一致。因此在全空间中，任一紧集的像满足 $\|R\|+\|N\|=O(s)$。

记 $H=\operatorname{tr}N^{-1}$，用密度 $\rho(R,N)=\det N$ 乘通常的 Lebesgue 测度。固定 $N$ 时，线性映射 $R\mapsto N^{-1} R A$ 的迹为 $H\operatorname{tr} A$。固定 $R$ 时，$N'$ 的线性化为
$$
Y\longmapsto -N^{-1}YQ-QYN^{-1},\qquad Y=Y^\top .
$$
在 $N=\operatorname{diag}(\nu_i)$ 的正交坐标下，记 $q_i=Q_{ii}$。对角独立条目对散度的贡献为 $-2q_i/\nu_i$，非对角独立条目 $i<j$ 的贡献为 $-q_j/\nu_i-q_i/\nu_j$。相加得到 $-H\operatorname{tr} Q-\operatorname{tr}(N^{-1}Q)$。对角化是在计算某点的线性迹时一次完成的坐标变换，允许重特征值。由 $ (\log\det N)'=\operatorname{tr}(N^{-1}Q)$，联合流相对于 $\rho$ 的散度恰为
$$
\operatorname{div}_{\rho}V= H(\operatorname{tr}A-\operatorname{tr}Q). \tag{1}
$$

## 两个平方恒等式给出散度的下界

取某个紧初值集，选常数 $a\ge\sup\|C\|$。令 $B=aN^{-2}$、$S=I+B-G=N^{-1}(aI-C)N^{-1}\succeq0$，并令 $T=F^\top(I-B)F$。直接展开得到
$$
 I_n-T=(I_n-F^\top F)^2+F^\top S F\succeq0,\qquad
 k-\operatorname{tr}T=\operatorname{tr}((I_k-G)^2)+\operatorname{tr}(GS)\ge0.
$$
最后一项的符号来自 $G,S\succeq0$ 时两因子乘积的迹非负。于是
$$
\operatorname{tr}A-\operatorname{tr}Q+\operatorname{tr}(BQ)
 =\operatorname{tr}\!ig(A(I_n-T)\big)
 \ge \ell\operatorname{tr}(I_n-T)\ge \ell(n-k)=:d>0.
$$
又由逆矩阵求导和迹的循环性，$H'=-\operatorname{tr}(N^{-2}Q)\le0$。代入 (1) 得
$$
 \operatorname{div}_{\rho}V\ge dH+aHH'.
$$
设 $J_\rho(s)$ 是流映射对该加权测度的正 Jacobian。沿每条轨道积分得到
$$
 \log J_\rho(s)\ge d\int_1^s H(u)\,du
  +\tfrac a2\big(H(s)^2-H(1)^2\big). \tag{2}
$$

## 零测与物理时间

在 $h=\lim_{s\to\infty}H(s)>0$ 的每条轨道上，(2) 给出 $J_\rho(s)\ge c\exp(dhs)$；$c,h$ 可依赖该轨道。另一方面，在全空间维数 $D=kn+k(k+1)/2$ 中，初值紧集 $K$ 的时刻 $s$ 像包含在半径 $O_K(s)$ 的球中，其上 $\rho=O_K(s^k)$。光滑 ODE 的有限时映射具有唯一逆轨且是局部微分同胚，换元给出
$$
\int_K J_\rho(s)\,\rho\,dR\,dN=O_K(s^{D+k}).
$$
在正整数 $s\to\infty$ 上对 $J_\rho(s)/s^{D+k}$ 应用 Fatou 引理，其下极限为无穷的初值在 $K$ 中为零测。取可数紧穷尽即可覆盖整个正定域。初始时 $s=1$ 就是原坐标 $(W,M)$，光滑正密度 $\det M$ 与独立条目 Lebesgue 测度有相同零集。

因此几乎处处 $H(s)\to0$，进而 $\|N^{-1}\|\to0$，由守恒式得 $FF^\top\to I$。对任意 $0<\epsilon<1$，最终有 $N'=Q\succeq\ell(1-\epsilon)I$。积分、除以 $s$、再令 $\epsilon\downarrow0$，得到所述物理反馈下界。

公式 (1) 的独立对称条目计数和公式 (2) 的符号已分别复核。先前按固定 $C$ 推导的 [纤维证明](HebbianEndpointPersistenceVolume.md) 保留，可同这份全空间推导交叉核对。[Fatou 测度步骤](HebbianPolynomialVolume.lean)

## 从两条轨道构造真实的初值导数

这个构造给出一种在独立上三角坐标中接入变分公式的方法。令 $z=(R,N)$、$\widehat z=(\widehat R,\widehat N)$ 为正定域中的两个状态，$F=N^{-1}R$、$\widehat F=\widehat N^{-1}\widehat R$，并记 $G=(F+\widehat F)/2$。固定这两个状态，对一个增量 $(X,Y)$ 定义线性映射
$$
 U=\widehat N^{-1}(X-YF),\qquad B(z,\widehat z)(X,Y)=(UA,\ UAG^\top+GAU^\top).
$$
第二个分量是对称矩阵，在实际坐标中只取其独立条目。取 $(X,Y)=\widehat z-z$，左乘 $\widehat N$ 即得 $U=\widehat F-F$。展开第二项、消去交叉项，得到精确恒等式 $V(\widehat z)-V(z)=B(z,\widehat z)(\widehat z-z)$。$B$ 仅涉及矩阵乘法及正定矩阵的逆，故在两端点上联合光滑。这里的 $B$ 在对角线上本身就是场的导数。

固定有限时刻 $S>1$ 和初态 $x$，取相邻初态 $y$。令 $z_x,z_y$ 为各自的真实端点轨道。再解线性方程
$$
 J_y'=B(z_x,z_y)J_y,\qquad J_y(1)=I.
$$
对每条有限时轨道，$B$ 有界，$J_y$ 的范数至多按指数增长，因而在整个 $[1,S]$ 存在。更具体地，原轨道的一个小闭管紧含于正定域，在固定时间窗内相邻轨道均在管内；在这个管上 $B$ 有一致界。把 $(z_x,z_y,J_y)$ 看作一个常微分方程，其右端在管与有界的 $J_y$ 区域内光滑。初值连续依赖给出 $J_y(S)\to J_x(S)$。由精确两点恒等式，$z_y-z_x$ 与 $J_y(y-x)$ 满足同一齐次线性方程且初值相等。于是
$$
 \Phi_S(y)-\Phi_S(x)-J_x(S)(y-x)=(J_y(S)-J_x(S))(y-x)=o(\|y-x\|).
$$
故 $D\Phi_S(x)=J_x(S)$，从而变分行列式确实就是体积换元中出现的行列式。这个证明由对提升方程的普通初值连续依赖即可推出所需的可微性。初值处 $\det J=1$，由线性方程唯一性（或解逆基本矩阵方程）可知它在整个有限时段均为正。

换元也可以在原 Lebesgue 测度上使用未归一化的 $j(s,x)=|\det D\Phi_s(x)|\det N(s,x)$。它与 $J_\rho(s,x)$ 相差因子 $\det N(1,x)>0$，每条轨道的指数率相同。若 $\Phi_s(K)\subset sD$，$D$ 有限体积，且 $b$ 是 $D$ 上密度的上界，则
$$
 \int_K j(s,x)\,dx \le b\,\operatorname{vol}(D)\,s^{\dim z+k}.
$$
这里用的是任意单射可微映射的面积公式与密度的 $k$ 次齐次性。[换元及独立坐标下的行列式齐次性](HebbianWeightedImage.lean)

## 正定裕度建立时间的测度界

同一论证还给出如下有限时间估计。固定正定域内的初值紧集 $K$，令 $a\ge\max(1,\sup_K\|C\|)$、$B_0=\sup_K H(1)$、$p=kn+k(k+1)/2+k$。对 $s>1$ 与 $u>0$，有
$$
 \operatorname{Leb}\{x\in K:H_x(s)\ge u\}\ \le\ C_K s^p\exp[-d u(s-1)],\qquad d=(n-k)\lambda_{\min}A.
$$
因为 $H_x$ 单调不增，左端集合上 $\int_1^s H_x(v)\,dv\ge u(s-1)$。式 (2) 给出 $J_\rho(s,x)\ge\exp[d u(s-1)-aB_0^2/2]$。乘上 $\inf_K\det N(1)>0$，用上节的多项式积分界即可；空紧集时结论平凡。所用常数与 $u,s$ 无关。

取 $u=(2a)^{-1/2}$。一旦 $H_x(s)\le u$，所有 $v\ge s$ 都有 $\|N(v)^{-1}\|_{\mathrm{op}}\le u$。由守恒式及 $C\succeq-aI$，$F(v)F(v)^\top\succeq\tfrac12 I$，进而 $N'(v)\succeq\tfrac12\ell I$。对所有 $v\ge 2s$，$N(v)/v\succeq(\ell/4)I$。故若在某个 $v\ge 2s$ 仍有反馈特征值低于 $\ell/4$，其初值必已属于上述小集合。由于轨道连续，存在这种违反时刻的集合可用可数个稠密时刻表示。用物理时间 $T=\tfrac12\log(2s)$ 表示，存在 $C_K',c_K>0$，使对充分大的 $T$ 有
$$
 \operatorname{Leb}\{x\in K:\exists t\ge T,\ \lambda_{\min}M_x(t)<\ell/4\}
 \le C'_K\exp(2pT-c_K e^{2T}).
$$
这给出了在整个尾段取得正定下界所需时间的分布估计，也可取 $T\to\infty$ 直接推出端点的几乎处处持续正定性。该估计不需要预先知道所选标架或主子空间。

## 在有限时间内构造解族和变分矩阵

固定任意 $S>1$。用一个光滑、紧支撑、取值在 $[0,1]$ 的函数 $\chi(R,N)$ 同时乘缩放场的两个分量，支撑紧含于正定域，并在下述物理紧集上取一。所得场可按零延拓到整个线性空间，因而有界且全局 Lipschitz。任意初值有界集与时间窗 $[1,S]$ 上均可用一次 Picard 构造取得联合连续的解族。具体地，若截断场的全局范数界为 $L$，初值在半径 $r$ 的球内，则半径 $r+L(S-1)$ 的球满足 Picard 的映入自身要求。

截断保持两条对所有初态紧集 $K$ 一致的先验估计。首先，$N'=\chi FAF^\top\succeq0$，故 $N(s)\succeq N(1)\succeq bI$，其中 $b$ 是 $K$ 上最小反馈特征值的下界。其次，$(RR^\top-N^2)'=\chi(QN+NQ)-\chi(QN+NQ)=0$。于是 $\|F\|_{\rm op}^2\le1+b^{-2}\sup_K\|C\|_{\rm op}$。这给出 $\|R'\|,\|N'\|$ 的界，只依赖 $K,A$，与截断如何选择无关。由此可先算出 $[1,S]$ 上包含所有轨道的有界闭盒，再选择支撑紧含于 $N\succ0$ 的 $\chi$ 在该盒与 $N\succeq bI$ 的交集上等于一。每条截断轨道在整个时间窗都满足原缩放方程，免去延拓可能在边界停止的额外假设。

变分方程也只需要一个有限时间窗。对任意连续算子路径 $L(t)$，令 $K_0=\sup_{[a,b]}\|L(t)\|$、$R_0=1+\|u_0\|e^{K_0(b-a)}$。以光滑截断 $g(u)=\chi_0(u)u$ 替换 $u'=L(t)u$ 的右端为 $L(t)g(u)$，其中 $\chi_0=1$ 于半径 $R_0$ 的闭球、处处介于零与一。截断场有界且一致 Lipschitz。Grönwall 在整个区间给出 $\|u(t)\|\le\|u_0\|e^{K_0(t-a)}<R_0$，故这就是原线性方程的解。取状态为线性算子、初值为恒等映射便得基本解。[有限时基本解存在](HebbianLinearFlowExistence.lean)；[基本解对系数的连续依赖](HebbianLinearFlowDependence.lean)。

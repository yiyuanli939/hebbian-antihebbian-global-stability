# 任意严格参数的全维散度障碍

固定 $0<\tau<1/2$；取 $k=2,n=3$、$A=\mathrm{diag}(a,2,1)$，其中 $a>\max\{2,6\tau/(1-2\tau)\}$。外侧谱隙为 $2-1=1$。取 $W$ 的两行为 $ae_1^\top,0$，$M(t)=\mathrm{diag}(a,e^{-t/\tau})$。此时 $F=M^{-1}W$ 的两行为 $e_1^\top,0$，代入两条原方程可逐项验证，这是整个正半轴上的合法解。

令 $s=e^{t/\tau}$，按共同缩放 $R=sW,N=sM$ 取密度 $\rho=\det N$，记从 $s=1$ 起的加权流 Jacobian 为 $J_\rho(s)$。沿上述解 $N=\mathrm{diag}(as,1)$、$\operatorname{tr}Q=a$。将这些值代入 `HebbianStrictScaledDivergence.common_weighted_divergence` 给出
$$
(\log J_\rho)'=6(1-2\tau)/s+\beta(1+1/(as)),\qquad
\beta=2\tau(a+3)-a<0.
$$
因此 $J_\rho(s)=s^{6(1-2\tau)+\beta/a} e^{\beta(s-1)}$ 指数收缩。在这条轨道上若改用相对 $\rho$ 至多作多项式增长的密度，或做 Jacobian 至多多项式增长的光滑坐标变化，其长期指数仍然为负。此事实排除了依赖全维 Jacobian 在所有欠裕度轨道上超多项式膨胀的证明。该族初值自身为零测；它不构成原命题反例。已知正迹窗口见 `HebbianActiveTraceWindow.md`。内点极值论证 `HebbianOrbitFloors` 假设紧不变族的各状态均正定，不能用奇异聚点补其前提。

## 变分方程中能补偿负迹的一项密度

沿上述解令 $y=\delta R_{21}, \eta=\delta N_{12}$。这是精确的不变二维变分块：
$$
y'=\tfrac{1-2\tau}{s}y+2\tau a(y-\eta),\qquad \eta'=a(y-\eta).
$$
取 $b=(1-1/(as))y-\eta$，直接求导得 $b'=-[(1-2\tau)a+2\tau/s]b$。因此对这个线性化流，时间依赖密度 $|b|^{-p}\rho$ 在 $p<1$ 时局部可积，且其加权 Jacobian 的指数变成 $\beta+p(1-2\tau)a$。取 $1-6\tau/[(1-2\tau)a]<p<1$ 即可使其严格为正。本公式只处理变分系统。

在真实非线性系统中，$-b$ 正是把输出坐标轴跟随高特征值的非零输入列之后，$N$ 的非对角分量的一阶变分。例证为 $w=R e_1$ 时的函数 $\det(w,Nw)/\|w\|^2$，它在所选解的一阶变分为 $-b$。一般状态在该函数为零时仍有其他输入列贡献的 $Q_{12}$ 强迫项；因此直接以它的负次幂作全局密度，导数出现没有固定符号的强迫项除以该函数。要从线性补偿获得全问题的零测结论，须控制这项，或构造真实流所保持的相应零水平集。

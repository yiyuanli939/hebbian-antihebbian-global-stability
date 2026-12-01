# 原 Lyapunov 函数的右端时间尺度区间

在 $A=\operatorname{diag}(5,4,1),\ k=2$ 时，原先的能量
$$
L=J-\frac{\alpha}{2}\|R\|_F^2-\frac{\beta}{2}\|D\|_F^2
$$
可用一组固定权重 $\alpha=1/200,\ \beta=46/200$ 证明整个闭区间 $59/120\le\tau\le1/2$ 上的严格耗散。区间宽度为 $1/120$，是原显式宽度 $1/40000$ 的 $1000/3$ 倍。左边包络能量的显式判据为 $\tau\le2/\kappa=2/5$，这两份具体的耗散证书仍隔着 $(2/5,59/120)$。逐谱剥离另行给出了该区间内的数学结论。本文的常数是保守充分条件，未求同一能量能达到的最宽区间。

推导沿用 [HebbianEndpointWindow.md](HebbianEndpointWindow.md) 的记号。将 $A,W,M$ 同时除以 $\ell=\lambda_{\min}(A)$，时间不变，以下取 $\ell=1$，$\kappa=\lambda_{\max}(A)/\ell$。写 $G=WW^\top,\ B=G^{1/2},\ U=B^{-1}W,\ P=U^\top U,\ S=UAU^\top,\ K=UA(I-P),\ R=M-S,\ D=G-M^2,\ J=\operatorname{tr}S$，并记 $q=\|K\|_F,\ r=\|R\|_F,\ z=\|D\|_F,\ d=1-2\tau$。

## 1. 把卷积的两端都用于估计

沿任意正定内部紧不变集中的完整轨迹，上一份[谱盒证明](HebbianSpectralPeeling.md)给出 $I\preceq M,B,S\preceq\kappa I$。并且
$$
B^2=(1-d)M^2+d\mathcal C,\qquad
\mathcal C=\int_0^\infty4e^{-4s}M(t-s)^2\,ds,\qquad I\preceq\mathcal C\preceq\kappa^2I .
$$
记 $E=B-M,\ H=M^{-1},\ T=B^{-1}HB,\ X=HB$，以及
$$
e=\sqrt{1+d(\kappa^2-1)}-1,\qquad u=1-\kappa^{-1}.
$$
下列三个界分别用于控制特征方向、Frobenius 残差和反馈乘积：
$$
\|E\|_{\rm op}\le e,\qquad \|E\|_F\le z/2,\qquad \|X\|_{\rm op}\le1+e .
$$
第一条由平方根的算子单调性得到。上端的标量差为 $\sqrt{(1-d)t^2+d\kappa^2}-t$，在 $1\le t\le\kappa$ 上最大为 $e$；下端误差最大为 $\kappa-\sqrt{(1-d)\kappa^2+d}\le e$，最后一步由平方根的凹性应用于两个互补的凸组合得到。第二条用 $BE+EM=D$ 在 $B,M$ 的左右特征基中逐项估计。第三条用 $XX^\top=HB^2H\preceq(1-d)I+d\kappa^2H^2$。

## 2. 三个导数界

有 $T-H=B^{-1}[H,E]$。将 $H$ 减去其谱区间中点，得 $\|T-H\|_{\rm op}\le u e$。用 $J'=4\operatorname{tr}(K^\top T K)$ 得
$$
J'\ge4(\kappa^{-1}-ue)q^2 .
$$
记 $N=XSX^\top-S,\ n=\kappa(2+e)/2$。展开 $N=(X-I)SX^\top+S(X^\top-I)$ 得 $\|N\|_F\le nz$。若 $\Omega=U'U^\top$，则
$$
B\Omega+\Omega B=2(HES-SEH),\qquad
S'=[\Omega,S]+2(TKK^\top+KK^\top T^\top).
$$
在 Frobenius 内积的矩阵空间上，$E\mapsto HES$ 与 $E\mapsto SEH$ 为自伴正算子，谱在 $[1/\kappa,\kappa]$。它们之差的算子范数至多为 $\kappa-1/\kappa$。因 $B\succeq I$，得到 $\|\Omega\|_F\le(\kappa-1/\kappa)z/2$。可取
$$
v=(\kappa-1)(\kappa-1/\kappa)/2,\qquad
\|[\Omega,S]\|_F\le vz .
$$
用 $\tau M'=-R+N,\ \|R\|_{\rm op}\le\kappa-1$ 和 $\|T\|_{\rm op}\le1+ue$，在水平项中对 $KK^\top$ 用迹范数，得到
$$
(\tfrac12r^2)'\le-r^2/\tau+(n/\tau+v)rz+
4(\kappa-1)(1+ue)q^2 .
$$

对 $D$ 保留反馈项中的正贡献。令 $\{Z,Y\}=ZY+YZ$，在 $M$ 的正交特征基中定义自伴乘子
$$
(\mathcal P Z)_{ij}=(m_i/m_j+m_j/m_i)Z_{ij}.
$$
其最小特征值至少为 $2$，最大特征值至多为 $\kappa+1/\kappa$。在 $N$ 中用 $S=M-R$ 和 $X=I+HE$ 展开。因为 $D=\{M,E\}+E^2$，逐项相乘得
$$
\begin{aligned}
\{M,N\}={}&\mathcal P D-\mathcal P(E^2)+\{M,HEMEH\}\\
 &-\{M,HER+REH+HEREH\}.
\end{aligned}
$$
这里 $HEMEH=H E M E H$，$HEREH=H E R E H$。前一行的两项误差合计范数至多为 $c e z$，其中 $c=(\kappa+\kappa^{-1})/2+\kappa$；分别使用 $\|E^2\|_F\le ez/2$ 和 $\{M,HEMEH\}=\{H,EME\}$。后一行的范数至多为 $[2(1+\kappa)e+2e^2]r$。由
$$
D'=-4D+(d/\tau)\{M,R\}-(d/\tau)\{M,N\},
$$
得到
$$
(\tfrac12 z^2)'\le-
\left[4+\frac d\tau(2-ce)\right]z^2+
\frac d\tau b\,rz,\qquad b=2\kappa+2(1+\kappa)e+2e^2.
$$

## 3. 选权重时只需检查一个二维矩阵

写 $t=\beta/\alpha>0$。以上三式相减：
$$
L'\ge \big[4(\kappa^{-1}-ue)-4\alpha(\kappa-1)(1+ue)\big]q^2
+\frac{\alpha}{\tau}\big[r^2-(A_0+tB_0)rz+t C_0z^2\big],
$$
其中
$$
A_0=n+\tau v,\qquad B_0=db,\qquad C_0=4\tau+d(2-ce).
$$
固定 $\tau$ 时，选权重的严格 Schur 条件为 $(A_0+tB_0)^2<4t C_0$。当 $B_0>0$，最佳判别点为 $t=A_0/B_0$，存在这样的 $t$ 等价于 $A_0B_0<C_0$。要覆盖闭区间，可以用统一上、下界选一个固定 $t$，此时也覆盖 $d=0$。

对 $k=2,\ \kappa=5$，还可降低 $v$。对任意二阶反对称矩阵都有 $B\Omega+\Omega B=(\operatorname{tr}B)\Omega$。设 $p=\lambda_{\max}(M)\ge1$，则 $\operatorname{tr}B\ge\sqrt{1-d}(1+p)$，算子 $E\mapsto HES-SEH$ 的范数至多 $5-1/p$。因 $5-1/p\le2(1+p)$，得
$$
\|\Omega\|_F\le 2z/\sqrt{1-d},\qquad v=8/\sqrt{1-d}.
$$
在 $0\le d\le1/60$，可统一使用以下有理数界。平方即可检查含根号的不等式。
$$
e<23/125,\quad v<202/25,\quad n<273/50,\quad
b<123/10,\quad c=38/5,\quad ce<2.
$$
于是 $A_0<19/2,\ B_0\le41/200,\ C_0\ge59/30$。取 $t=46$，则
$$
4t C_0-(A_0+tB_0)^2\ \ge\
184\cdot\frac{59}{30}-\left(\frac{19}{2}+46\cdot\frac{41}{200}\right)^2
=\frac{105653}{30000}>0 .
$$
取 $\alpha=1/200$ 时，$q^2$ 系数大于 $4(1/5-(4/5)(23/125))-(4/200)\cdot4(1+(4/5)(23/125))>0$。从而 $L'$ 在完整紧极限集上严格控制 $q^2+r^2+z^2$。这些界依赖完整轨道，不必假定原始轨迹在所有时刻都处于谱盒内。具体应用时，可借助连续性和严格裕量将各系数界略微放宽到极限集邻域，从而获得尾段耗散；也可直接在紧的内部 ICT 极限集上使用 $-L$。其导数为零只可能在平衡点；在那里 $L=J$，可能值是有限多个输入特征值的选取和。因此 Lyapunov 的有限临界值判据已足以推出该集都是平衡点。

若直接把上述三式的充分判据代到 $\tau=2/5$，则 $d=1/5,\ e=\sqrt{29/5}-1>7/5$，使 $C_0=8/5+(1/5)(2-(38/5)e)<0$。因此该下界连 $z^2$ 的正确符号也无法证出，调换正权重不能让此 **Schur 下界** 在接点成立。这不排除保留更多矩阵结构后，同一个 $L$ 仍能在接点耗散。

## 4. 所有条件数的统一充分区间

取任意 $\kappa\ge1$、任意输出维数，使用第 2 节的一般 $v$。下面一组简单的固定权重足以给出统一量级：
$$
d\le(4\kappa^3)^{-1},\qquad \alpha=(2\kappa^2)^{-1},\qquad t=2\kappa^4 .
$$
确切地，$e\le d(\kappa^2-1)/2\le1/(8\kappa)$，故 $ce\le1/4$；$n\le17\kappa/16,\ v\le\kappa^2/2,\ b\le81\kappa/32$。于是 $A_0\le21\kappa^2/16,\ B_0\le81/(128\kappa^2),\ C_0\ge4\tau\ge3/2$。有
$$
(A_0+tB_0)^2\le (165/64)^2\kappa^4<12\kappa^4\le4t C_0 .
$$
$q^2$ 系数至少为 $7/(2\kappa)-9/(4\kappa)>0$。因此一般充分区间可以写作 $1/2-1/(8\kappa^3)\le\tau\le1/2$。对于左包络判据已经覆盖 $\tau\le1/2$ 的 $\kappa\le4$，合并后没有空隙。对于 $\kappa>4$，两个一般区间接壤的充分条件是 $4\kappa^3-16\kappa^2\le1$；对于更大的条件数，这个统一下界本身不能填补中间参数。本节只依赖圈定的谱盒和同一 Lyapunov 函数，对全谱 ICT 归纳没有依赖。

**核验范围。** 此文为矩阵估计及有理数核验的书面证明。一般谱盒、边界吸引域和主平衡点的选取分别使用项目中的配套证明；本文件未生成新的 Lean 定理。参考 [原右端窗口](HebbianEndpointWindow.md)、[包络判据](HebbianEnvelopeWindow.md) 和[全谱剥离](HebbianSpectralPeeling.md)。

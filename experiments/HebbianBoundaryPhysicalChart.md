# 严格参数区间的边界零测可直接在物理坐标证明

设 $0<\tau<1/2$。这里使用主稿 II.1–II.4 已证明的结论。对一条混合秩塌缩轨道，设保留输出维数为 $0<r<k$，$q=k-r$。平行框架、保留权重 $(X,B)$、归一化小反馈 $P$ 都有单点极限，$f\to0,\ d\to0$。本节给出 II.5 的另一种证明，以减少正式化时的测度坐标转换。

## 物理相空间的一张图

在极限保留平面附近固定一组正交基，把该平面附近的 $r$ 维子空间表示成 $z\in\mathbb R^{q\times r}$ 的图像。选取截面
$$
 Q_r(z)=\binom{I_r}{z}(I+z^\top z)^{-1/2},\qquad
 Q_q(z)=\binom{-z^\top}{I_q}(I+zz^\top)^{-1/2},\qquad Q=(Q_r,Q_q).
$$
在谱簇分离的物理区域，$z$ 由 $M$ 的大谱投影唯一确定。在这个基中定义
$$
 Q^\top M Q=\operatorname{diag}(B,dP),\qquad Q^\top W=\binom X{dPf},
 \qquad d>0,\quad P\succ0,\quad \operatorname{tr}P=1 .
$$
这里还要求 $\lambda_{\min} B>\lambda_{\max}(dP)$。由 $Q(z)$ 给出的这两个等式是恢复物理状态的光滑逆变换。从物理状态取回坐标时，用分离谱簇的光滑投影、光滑的图像坐标、取迹及正定小反馈的逆。重根可以出现在任一簇内。坐标数为
$$
 rq+rn+\tfrac12r(r+1)+\big(\tfrac12q(q+1)-1\big)+1+qn
 = kn+\tfrac12k(k+1).
$$
因此一张图覆盖的是原物理相空间的一个开集。$d=0$ 是论证中加入的边界，在那里不要求能重建 $P,f$。

## 截面框架的方程

写 $Q^\top\dot Q=\left(\begin{smallmatrix}K_r&-U\\U^\top&K_q\end{smallmatrix}\right)$。取 $\dot Q_r$ 对 $Q_q$ 的分量，因 $Q_q^\top (I;z)=0$，得到
$$
 U^\top=(I+zz^\top)^{-1/2}\dot z(I+z^\top z)^{-1/2}.
$$
所以 $\dot z=\mathcal G_z(U)$ 对 $U$ 线性，对 $z$ 光滑；$K_r,K_q$ 是相应的斜对称矩阵，同样光滑且对 $U$ 线性。原方程在交叉块上仍给出
$$
 BU-UdP=B^{-1}XAf^\top/\tau .
$$
在 $d=0,\ B\succ0$ 的邻域，这个 Sylvester 算子的逆光滑，且 $U=O(\|f\|)$。令 $J=fAf^\top$，并取 $ds=dt/d$。得到
$$
\begin{aligned}
 z_s&=d\,\mathcal G_z(U),\\
 X_s&=d(2B^{-1}XA-2X+UdPf-K_rX),\\
 B_s&=d\big((B^{-1}XAX^\top B^{-1}-B)/\tau+[B,K_r]\big),\\
 d_s&=d(\operatorname{tr}J-d)/\tau,\\
 P_s&=(J-P\operatorname{tr}J)/\tau+d[P,K_q],\\
 f_s&=P^{-1}(2fA-U^\top X-Jf/\tau)+(1/\tau-2)df-dK_q f .
\end{aligned}
$$
这里 $[B,K]=BK-KB$。最后一式中，微分 $f=(dP)^{-1}Y$ 产生的 $(dP)^{-1}K_q(dP)f$ 与 $\dot Y$ 的对应项抵消。以上右端在 $d=0,\ B,P\succ0$ 附近光滑，并保留 $\operatorname{tr}P=1$。

在每条塌缩轨道的极限，$(X_*,B_*)$ 是保留系统的平衡。$d=f=0$，且 $U,K_r,K_q$ 都为零。除 $f$ 块外，线性化全为零。$f$ 块为
$$
 H\longmapsto P_*^{-1}H(2A-A\Pi/\tau),\qquad
 \Pi=X_*^\top B_*^{-2}X_* .
$$
$\Pi$ 是秩 $r$ 且与 $A$ 交换的正交投影。右因子在 $\ker\Pi$ 上正定，在 $\operatorname{im}\Pi$ 上负定，左因子正定。因此有 $q(n-r)>0$ 个正特征值。新截面使 $X_s$ 多出 $-dK_rX$ 等项，这些项在极限处的一阶导数均为零。

## 从局部滞留到零测初值

截面框架与平行框架的换基是分块正交的。两套框架均沿该轨道趋于定值，因此变换后的 $X,B,P,f,d,z$ 仍共同收敛到一个点。快时间趋于无穷。对每个可能的端点，在其光滑延拓的一张图中取局部中心稳定定理的滞留邻域；永久留在该邻域的点构成零测集。取端点邻域的可数子覆盖。每条塌缩物理轨道在某个整数物理时刻起都留在其中一个邻域。

对每个邻域的零测集合，先限制至 $d>0$，再用上述光滑物理坐标图取回，其结果仍是物理初值维度中的零测集。最后用原始物理流的有限时逆像并在整数时刻上取可数并。这里允许坐标图的雅可比在 $d\downarrow0$ 时趋零，零测集只在开集 $d>0$ 上作光滑变换。这个证明直接在物理维数内使用局部滞留定理；主稿的平行框架加整条纤维积分仍是独立的测度论证。

[边界线性化的正模](HebbianBoundaryUnstable.lean) 已用 Lean 检查。以上坐标图的光滑构造及其与原方程的变换截至本次记录为书面推导。

## 只用普通矩阵逆的局部截面

为在 Lean 中建立物理图，也可在每个端点的固定正交基中以 Cayley 变换替换上述截面。设
$$
 K(z)=\begin{pmatrix}0&-z^\top\\z&0\end{pmatrix},\qquad
 Q(z)=(I+K(z))(I-K(z))^{-1}.
$$
这是原点附近光滑的正交矩阵，且 $DQ(0)[h]=2K(h)$。由 $Q$ 的前 $r$ 列取下方块乘以上方块的逆，就得到普通的平面图像坐标。此映射在零处的导数为 $2I$，故局部为微分同胚。同时 $h\mapsto(Q^\top DQ[h])_{21}$ 在零处等于 $2h$，因而缩小邻域后可逆，其逆光滑。由此仍可从 $U^\top$ 光滑线性求出 $\dot z$ 以及 $K_r,K_q$。方程中无需任何矩阵平方根的导数。

可单用逆函数定理验证重构映射在每个 $d>0$ 处是局部微分同胚。对物理反馈的一阶变分，共轭到 $Q$ 坐标后，右上块为 $B\,\delta U-\delta U\,dP$。若 $\delta M=0$，由簇间谱隙及 Sylvester 可逆性得 $\delta U=0$，故 $\delta z=0$，继而 $\delta B=\delta(dP)=0$。取迹给出 $\delta d=0$，再由 $d>0$ 得 $\delta P=0$。若 $\delta W=0$，随即得到 $\delta X=0$ 和 $dP\,\delta f=0$，所以 $\delta f=0$。源与目标维数相同，因此导数可逆。这个构造把“恢复坐标时谱投影光滑”化归为普通局部逆定理，也允许大小簇内部有任意重数。

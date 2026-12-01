# Hebbian 主子空间学习的一个全局收敛特例

2026-12-01 · 工作证明

**定理。** 设输入协方差矩阵 $A$ 正定，$1\le k<n$，且 $\lambda_1=\cdots=\lambda_k=\lambda>\lambda_{k+1}$。设 $U$ 的列是主子空间的一组正交基。对每个 $\tau>0$、每个正定 $M_0$ 和每个满足 $\det(W_0U)\ne0$ 的 $W_0$，下述方程的解全局存在，并收敛到单个平衡点。极限滤波器的行向量正交归一，行空间为 $\operatorname{im}U$。这个条件对几乎所有初值成立。$k=1$ 时，顶端谱相等的假设自动成立。

$$
\dot W=2(M^{-1}WA-W),\qquad
\tau\dot M=M^{-1}WAW^\top M^{-1}-M.
$$

此处 $M$ 在实对称正定矩阵空间中演化。模型与全参数猜想见 [Lipshutz 与 Lipshutz，§§2、3、7](https://arxiv.org/html/2601.13170v1)。下面的论证使用项目笔记中的能量候选，给出紧性、极限集合和点收敛的完整推导。文献优先权未确定。

## 1. 主子空间的坐标

取正交矩阵 $[U,V]$ 对角化 $A$。将 $A,M,W$ 分别换为 $[U,V]^\top A[U,V]/\lambda$、$M/\lambda$ 和 $W[U,V]/\lambda$，方程形式保持。沿用原字母，写 $A=\operatorname{diag}(I,D)$，其中 $0\prec D\prec I$，$W=[X,Y]$。引入 $S=XX^\top$、$C=S+YDY^\top$。方程成为

$$
\dot X=2(M^{-1}-I)X,\quad
\dot Y=2(M^{-1}YD-Y),\quad
\tau\dot M=M^{-1}CM^{-1}-M .
$$

向量场在 $M\succ0$ 上光滑。沿任一局部解，$X$ 满足连续系数线性方程，因而初始可逆性在其存在区间内保持。例外集合由非零多项式 $W_0\mapsto\det(W_0U)$ 的零点组成；取 $W_0=U^\top$ 即知该多项式非零。乘上对称矩阵空间中的正定初值集合仍为零测集。

## 2. 能量耗散

记 $p(m)=m^3/3-m^2/2+1/6$，令

$$ E=\operatorname{tr} C-\log\det S+4\tau\operatorname{tr}p(M). $$

由轨迹方程和迹的循环性分别得到

$$
\begin{aligned}
(\operatorname{tr}C)' &= 4\operatorname{tr}\big[M^{-1}(S+YD^2Y^\top)\big]-4\operatorname{tr} C,\\
(-\log\det S)' &=-4\operatorname{tr}(M^{-1}-I),\\
(4\tau\operatorname{tr}p(M))' &=4\operatorname{tr}\big[(I-M^{-1})C-M^3+M^2\big].
\end{aligned}
$$

相加后，若 $m_i$ 是 $M$ 的特征值，则

$$
\dot E=-4\|M^{-1/2}Y(D-D^2)^{1/2}\|_F^2
-4\sum_i\frac{(m_i-1)^2(m_i^2+m_i+1)}{m_i}.
$$

两项同时为零当且仅当 $Y=0$ 且 $M=I$。推导没有要求 $M$ 与 $XX^\top$ 可交换。

## 3. 排除奇异边界并确定极限集合

设 $s_i$ 是 $X$ 的奇异值。能量等于
$$
\sum_i(s_i^2-\log s_i^2)+\operatorname{tr}(YDY^\top)+4\tau\sum_i p(m_i).
$$
第一项中的每个加数至少为 1，且在 $s_i\to0$ 或 $s_i\to\infty$ 时发散。又 $D\succ0$，$p(m)=(m-1)^2(2m+1)/6\ge0$ 且在正无穷发散。因此 $E\le E(0)$ 保证 $X,Y,M$ 一致有界，并给出 $S\succeq cI$，其中 $c>0$ 仅依赖初值和参数。

还需单独控制 $M$ 的最小特征值。取 $0<\delta<\min(\lambda_{\min}(M_0),c^{1/3})$。若在首次接触时刻 $t_*$ 有 $M v=\delta v$，其中 $v$ 为固定单位向量，则 $v^\top M(t)v$ 从上方到达 $\delta$，导数必定非正。然而
$$ \tau v^\top \dot M(t_*)v=\delta^{-2}v^\top C v-\delta\ge c/\delta^2-\delta>0. $$
故 $M\succeq\delta I$。轨迹留在向量场光滑区域内的紧集，ODE 延拓定理给出全局存在。

由 LaSalle 不变性原理，极限集包含在 $\dot E=0$ 的最大不变子集里。沿该子集 $M=I$、$Y=0$，要使 $\dot M=0$ 必须 $S=I$。反过来这些状态均为平衡点。紧性于是给出 $S\to I$、$M\to I$、$Y\to0$。

## 4. 从子空间收敛到权重收敛

变量 $(S,M,Y)$ 满足闭方程，特别是
$$ \dot S=2[(M^{-1}-I)S+S(M^{-1}-I)]. $$
在 $(I,I,0)$ 处令 $G=\delta S$、$H=\delta M$、$Z=\delta Y$。线性化为
$$ \dot G=-4H,\qquad \tau\dot H=G-3H,\qquad \dot Z=2Z(D-I). $$
前两项每个对称分量的特征多项式为 $\tau r^2+3r+4$，所有根实部严格负。尾部各列的指数为 $2(d_j-1)<0$。光滑有限维系统的线性化稳定性定理给出局部指数收敛；第 3 节保证本题的每条轨迹最终进入该邻域。

由于 $X$ 有界且 $M^{-1}$ 一致有界，$\|\dot X\|_F\le 2\|M^{-1}\|\,\|I-M\|\,\|X\|_F$ 在时间上可积。所以 $X$ 收敛到单个矩阵 $R$。由 $XX^\top\to I$ 得 $R\in O(k)$。恢复尺度与坐标后，
$$ M_* = \lambda I,\qquad W_* = \lambda R U^\top,\qquad F_*=R U^\top . $$
这给出原题要求的权重极限。

## 适用边界

例如协方差谱为 $(5,5,1)$、网络有两个输出时，定理适用于几乎所有前馈权重与所有正定反馈权重。若谱改为 $(5,4,1)$，主块方程变成 $\dot X=2(M^{-1}X\Lambda-X)$，此前用于消去混合项的对数行列式导数会改变，初始可逆性的论证也需重做。这种非平坦主谱的几乎处处全局收敛仍待解决。

# Hebbian 网络何时能排除边界退化？

设 \(G=WW^\top\)、\(F=M^{-1}W\)、\(J=FAF^\top\)。假设 \(M(t)\succ0\)，输入 \(A\succeq\ell I\) 且 \(\ell>0\)。以下结论针对官方方程的每一个全局解，时间尺度覆盖 \(0<\tau\le 1/2\)。称下式为尾段下界：
\[
\exists T\ge0,\quad \forall t\ge T,\qquad
M(t)\succeq 2\tau\ell\left(1-e^{-(t-T)/\tau}\right)I. \tag{1}
\]

## 一个可以直接检查的初始条件

如果有 \(c\ge0\) 使
\[
G(0)-2\tau(M(0)-cI)^2\succ0, \tag{2}
\]
则 (1) 成立。输入可以有任意特征值重数，\(M(0)\) 与 \(G(0)\) 可以不对易。若 \(M(0)=mI\)，取 \(c=m\)，条件恰好化为 \(W(0)\) 满行秩。只要 \(k\le n\)，在固定的标量反馈初始化下，这覆盖 Lebesgue 几乎所有 \(k\times n\) 初始权重。非标量初值也可以直接代入 (2)。

例如，令 \(A=\operatorname{diag}(7,4,1)\)、\(M(0)=\operatorname{diag}(1,3)\)、\(G(0)=2I_2\)、\(\tau=1/2\)。直接计算 \(G(0)-M(0)^2=\operatorname{diag}(1,-7)\)。取 \(c=2\) 后，\(G(0)-(M(0)-2I)^2=I\)，所以 (1) 给出 \(\liminf\lambda_{\min}(M(t))\ge1\)。如果只知道 \(M(0)\) 的两个极端特征值，也可以取它们的中点为 \(c\)。这样 (2) 的一个充分条件是
\[
\lambda_{\min}(G(0))>\frac{\tau}{2}
 \bigl(\lambda_{\max}(M(0))-\lambda_{\min}(M(0))\bigr)^2.
\]

## 为什么可以把平方的中心移到 \(cI\)？

记 \(a(t)=ce^{-t/\tau}\)、\(H_c(t)=G(t)-2\tau(M(t)-a(t)I)^2\)。沿官方方程有
\[
\frac{d}{dt}\bigl[e^{4t}H_c(t)\bigr]
 =4e^{4t}\bigl[(1-2\tau)(M(t)-a(t)I)^2+a(t)J(t)\bigr]\succeq0. \tag{3}
\]
这里的平方是矩阵乘法。可以先展开 \(H_c=G-2\tau M^2+4\tau aM-2\tau a^2I\)，再代入 \(\tau\dot M=J-M\) 和 \(a'=-a/\tau\)。这个展开保留了 \(M\) 与 \(J\) 的乘法顺序。

取 \(\delta>0\) 使 \(H_c(0)\succeq\delta I\)。由 (3)，
\[
G(t)\succeq 2\tau(M(t)-aI)^2+\delta e^{-4t}I.
\]
取 \(\beta=\min\{\tau,\delta/[2(c^2+1)]\}>0\)。因为 \(a^2\le c^2 e^{-4t}\)，以及
\(M^2\preceq2(M-aI)^2+2a^2I\)（两边之差为 \((M-2aI)^2\)），故 \(G(t)\succeq\beta M(t)^2\)。从两边以 \(M^{-1}\) 作合同变换，得到 \(FF^\top\succeq\beta I\)。因而 \(J\succeq\ell\beta I\)，积分反馈方程即得
\[
M(t)\succeq e^{-t/\tau}M(0)+(1-e^{-t/\tau})\ell\beta I .
\]
特别地，存在统一的正下界。下节说明为何这已足以推出系数为 \(2\tau\ell\) 的 (1)。

## 对任意初始反馈的定量二择一

令 \(C=G-2\tau M^2\)，取任意 \(K\ge0\) 使 \(C(0)\succeq-KI\)。由 (3) 取 \(c=0\)，得到 \(C(t)\succeq-Ke^{-4t}I\)。如果在某个时刻 \(s\) 有 \(M(s)\succeq bI\) 且 \(2\tau b^2>Ke^{-4s}\)，从 \(s\) 重新启动方程可得到 (1)。严格区间内，初始正裕量使轨道有限时间进入 \(C\succeq0\)。端点处的证明利用 \(C(s+u)=e^{-4u}C(s)\)，先由 \(M(s+u)\succeq b e^{-2u}I\) 得到统一正下界，再把它代回反馈方程，积分出 (1)。完整的端点比较见源码。

因此，对任意输入谱和任意正定初始反馈，若 (1) 失败，则每个 \(t\ge0\) 都满足
\[
\lambda_{\min}(M(t))\le\sqrt{\frac{K}{2\tau}}\,e^{-2t}. \tag{4}
\]
只要轨道在任意晚的时刻都能回到同一个正下界，(4) 就不可能成立。该论证也把此前基于重复特征值的结果推广到闭端点。若 \(AE=\mu E,\ E^\top E=I_k\) 且 \(\det(W(0)E)\ne0\)，则 (1) 成立，且该行列式的例外初值在官方初值空间中零测。

## 退化还要求一个固定方向

若 (1) 失败，各时刻 \(C(t)\) 都不能是正半定矩阵。对每个 \(t\) 在同一个单位球面上考虑闭集
\[
S_t=\{v:\|v\|=1,\;v^\top e^{4t}C(t)v\le0\}.
\]
这些集合非空，而且随时间递减。球面紧性保证存在一个固定的非零 \(v\) 属于全部 \(S_t\)。可用任意范数挑选方向的代表元；Lean 取坐标最大范数。若 \(0<\tau<1/2\)，对每个 \(T\ge0\) 都有
\[
4(1-2\tau)\int_0^T e^{4t}\|M(t)v\|_2^2\,dt
 =e^{4T}v^\top C(T)v-v^\top C(0)v \le -v^\top C(0)v. \tag{5}
\]
又有 \(\|W(t)^\top v\|_2^2\le2\tau\|M(t)v\|_2^2\)，所以同一方向上两个量的加权平方都可积。端点处 (5) 的左边系数为零，固定方向结论仍成立。

式 (5) 还有一个可在纸上直接推出的严格区间结论。令 \(m_v(t)=v^\top M(t)v\)。由 \(\tau\dot M+M=J\succeq0\)，在 \(s\in[t,t+1]\) 上有 \(m_v(s)\ge e^{-1/\tau}m_v(t)\)。Cauchy–Schwarz 给出 \(\|M(s)v\|_2^2\ge m_v(s)^2/\|v\|_2^2\)，所以
\[
\int_t^{t+1}e^{4s}\|M(s)v\|_2^2\,ds
\ge \frac{e^{4t-2/\tau}}{\|v\|_2^2}\,m_v(t)^2 .
\]
左边趋于零，故任何不满足 (1) 的严格次临界轨道都有 \(e^{2t}\lambda_{\min}(M(t))\to0\)。在端点，同一缩放下 \(e^{2t}M(t)\) 按 Loewner 顺序单调非降；由 (4)，若端点轨道退化，则 \(e^{2t}\lambda_{\min}(M(t))\) 收敛到有限的严格正数。源码目前核验至 (5)，本段两个进一步的极限是书面推论。

## 核验与剩余问题

闭区间证明和两项推论所用的 22 个公开定理通过 Lean 4.33.1 公理审计，输出中仅有 propext、Classical.choice 和 Quot.sound。压缩包中的 ClosedAudit.lean 可复现 ClosedAudit.txt。源码使用官方的 IsSolution 定义。在已经构建官方题目模块的 Lean 4.33.1 环境中，按下列依赖次序编译，并将输出的 olean 所在目录加入 LEAN_PATH。

| 文件 | 主要内容 |
|---|---|
| HebbianGlobalBounds.lean，HebbianCone.lean，CodexHebbianUniformBounds.lean | 反馈比较、加权缺陷和迹上界 |
| HebbianEigenvolume.lean，HebbianEigenvolumePersistence.lean | 重复特征空间的回访与行列式零测集 |
| HebbianEndpointComparison.lean | 端点的两次反馈比较 |
| HebbianClosedPersistence.lean | 初始正裕量、回访和二择一 |
| HebbianSpectralPersistence.lean | 直接表为最小特征值的 (4)，以及固定标量初始化下几乎处处的 (1) |
| HebbianCenteredCone.lean | (2) 和 (3)，全时间相对 Gram 下界 |
| HebbianFixedCollapseDirection.lean | 固定方向与有限时域能量恒等式 (5) |

式 (1) 排除了反馈矩阵靠近奇异边界。官方主定理还要求在一般初值空间中排除零测例外以外的退化，并证明轨道最终选中主子空间、收敛到单个平衡点。上述条件与 (5) 给出了这些步骤可以使用的形式化结果。

# 条件体积论证的原坐标零集审计

固定原题的 (A,k,n,\tau)，其中 (1\le k<n)、(A\succ0)、(0<\tau\le1/2)。下面给出一个只需单轨有界性的换元版本。它允许有限时流仅定义在开子集上，覆盖原题对每个全局解的量词。

令 (E=\mathbb R^{k\times n}\times\mathbb R^{k(k+1)/2})，后一个因子用原题的上三角独立坐标 (u)；其组装矩阵为 (M_0=\mathrm{symOf}(u))。对整数 (m\ge1)，在正定开域中令 (U_m) 是包含 ([0,m]) 的最大前向解的初值集合。光滑 ODE 的有限时连续依赖和延拓给出 (U_m) 开，取其上的真解 (W(m;x),M(m;x))。固定 (m) 的映射
\[
\Psi_m: U_m\longrightarrow E,\qquad (W_0,u)\longmapsto (W(m;W_0,u),u)
\]
是 (C^1)。这一步用的是物理向量场在正定开域的常微分方程，允许解在负时间一侧只局部存在。每个初值的官方全局解由有限时唯一性在 ([0,m]) 与此真解一致。应当对 (U_m) 的每个初值使用该定理；直接对任意选出的可测解族声明可微并不足够。

若两点的 (Psi_m) 值相同，反馈初值相同。两解差分不等式给出 (|W(m;x)-W(m;y)|^2\ge e^{-4m}|W_0(x)-W_0(y)|^2)，故 (x=y)。在固定的独立条目坐标中，
\[
 D\Psi_m=\begin{pmatrix} D_{W_0}W(m)&D_uW(m)\\0&I\end{pmatrix},
 \qquad |\det D\Psi_m|=|\det D_{W_0}W(m)|.
\]
切向能量对称块用全矩阵的 Frobenius 范数，而这里的测度用独立条目。这不产生体积因子，因为矩形块是方阵，各初值使用同一基，反馈留存的导数是恒等。

对每个正整数 (R)，定义 Borel 集 (S_{m,R}=U_m\cap\{|u|\le R,\ |W(m;x)|\le R\})，并把 (g_{m,R}=|\det D\Psi_m|) 在 (S_{m,R}) 外延为零。开域上函数的连续性足以推出该延拓可测。有限维等维面积公式给出
\[
\int_E g_{m,R}(x)\,dx=\operatorname{Leb}(\Psi_m(S_{m,R}))
 \le \operatorname{Leb}(\overline B_R^{kn}\times\overline B_R^{k(k+1)/2})<\infty.
\]
该常数与 (m) 无关。即使尚无所有局部解在紧初值片上一致有界的形式化结论，此估计也成立。对非负可测函数应用 Fatou，得到 (Z_R=\{x:\liminf_m g_{m,R}(x)=+\infty\}) 的 Lebesgue 测度为零。故 (Z=\bigcup_{R\ge1}Z_R) 是一个与所选解无关的 Borel 零集。

现取任一官方全局解。已有逐轨道的物理上界给出 (sup_{t\ge0}|W(t)|<\infty)。选整数 (R) 大于该界和 (|u_0|)，则其初值属于每个 (S_{m,R})。若它没有最终正定下界，最小有序特征值的二择一给出在整条尾段上的 (lambda_{\min}(M(t))\le b e^{-2t})，某个 (b>0)。于是 (operatorname{tr}M^{-1}(t)\ge b^{-1}e^{2t})，代入条件 Jacobian 不等式，得到 (g_{m,R}\to+\infty)。初值因而已在 (Z)。这证明 (Z) 外每个合资格全局解都有最终正定下界。证明不要求预先知道有坏解的初值投影是否可测。

独立检查的前端代数包括 (G\le X^*X\Rightarrow X G^{-1}X^*\succeq I)（(X) 已由 (G\succeq e^{-4t}I) 证可逆），以及 (|H\mapsto M^{-1/2}H\Pi|_{HS}^2=\operatorname{tr}(M^{-1})\operatorname{rank}(\Pi))。后式按矩形矩阵单位逐项求和即可；它对每个时刻当场选取的投影成立，完全不需要投影随时间可微。严格的维数增益来自 (n-k>0)。

这是一份书面审计。Jacobian 真解微分、条件行列式增长及换元的全部接口仍须在正式提交中逐一接上。[条件体积原推导](HebbianConditionalVolume.md) · [有序谱分裂](HebbianOrderedSplitting.lean) · [单轨物理上界](HebbianUniformBounds.lean) · [Fatou 零测引理](HebbianPolynomialVolume.lean)

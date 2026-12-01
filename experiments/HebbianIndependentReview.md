# 全维数证明复核与端点修补 · 2026-12-01

当前主稿是 [HebbianGlobalStability.md](HebbianGlobalStability.md)。上一份对话记录只掌握了条件数窗口，且将平顶谱子定理作为当轮结果。本地进度更靠前：平顶谱已在 HebbianFlatTop.md 证明，主稿也已给出覆盖所有维数、所有允许重数和全部时间尺度的书面论证。本次从原方程独立复核了内部谱归纳、多个方向同时塌缩时的估计、极限框架的测度回拉，以及从平衡集合到单个权重极限的步骤。

## 原论文端点证明中的一个矩阵不等式

在 arXiv:2601.13170v1 附录 C 的引理 6 证明中，记
\[
G=WW^\top,\quad S=WAW^\top,\quad \ell=\lambda_{\min}(A).
\]
式 (14) 之后的一步使用了
\[
\operatorname{tr}(G^{-1}M^{-1}S)\ \ge\
\ell\operatorname{tr}(G^{-1}M^{-1}G).
\]
原文对终点稳定性的论证引用该步。尽管 $S\succeq\ell G$，正定矩阵 $G^{-1},M^{-1}$ 的乘积一般不对称。下面的精确数值显示，在合法状态上这个不等式可以反向。[原论文附录 C](https://arxiv.org/html/2601.13170v1#A3)

取
\[
 A=\operatorname{diag}(32,2,1),\quad
 W=\begin{pmatrix}1&1&-1\\0&1&0\end{pmatrix},\quad
 M=\tfrac1{10}\begin{pmatrix}5&-2\\-2&1\end{pmatrix}.
\]
此处 $k=2,n=3$，外侧谱隙为 $2-1=1$，$W$ 满行秩，$M\succ0$。精确相乘得到
\[
 G=\begin{pmatrix}3&1\\1&1\end{pmatrix},\quad
 S=\begin{pmatrix}35&2\\2&2\end{pmatrix},\quad
 G^{-1}M^{-1}=\begin{pmatrix}-5&-15\\25&65\end{pmatrix}.
\]
因此左边为 $-25$，右边为 $60$。原方程给出的 $(\log\det G)'=4[\operatorname{tr}(G^{-1}M^{-1}S)-k]$ 在该点为 $-108$。即便要求 $G-M^2\succ0$，该点也满足：两阶顺序主子式分别为 $271/100$ 和 $13201/10000$。取任意 $s>0$ 把 $(W,M)$ 同乘 $s$ 后，两边分别为 $-25/s$ 与 $60/s$，而 $G-M^2$ 缩小到原来的 $s^2$ 倍。因此单凭绝对缺陷很小也无法获得该迹不等式。这族瞬时状态否定了仅由矩阵正定序推出该迹比较的推理。论文是在假设塌缩后选取的一列时刻使用这一步；这个例子本身无法判定那些时刻的额外动力学性质，也没有给出正测度的失败初值。

主稿第 II.6 节已加入独立的端点边界证明。令 $N=e^{2t}M$，在全部初值坐标上使用正密度 $\det N$。两个平方恒等式给出散度下界，进而以体积增长排除几乎所有塌缩轨道。[现行全空间证明](HebbianEndpointJointVolume.md) 以及 [此前按守恒量固定纤维的独立证明](HebbianEndpointPersistenceVolume.md) 均有完整推导。

## 内部证明与边界证明的核验范围

**内部。** 在紧内极限集上，先由反馈历史给出 $M\succeq\ell I$ 与 $WW^\top\succeq\ell^2I$。令 $P$ 为最小输入特征空间的正交投影，$B=WP$。沿轨道 $V=\operatorname{tr}(BB^\top)$ 不增。若 $V'=0$，各响应列的耗散分别为零，$MB=\ell B$。固定 $v\in\operatorname{im}B$，函数 $v^\top M(t)v$ 在接触时刻取最小值。原方程遂给 $AW^\top v=\ell W^\top v$ 和 $WW^\top v=\ell^2v$。从而 $BB^\top B=\ell^2 B$，$V$ 只能取 $\ell^2 r$，$r\in\{0,\ldots,k\}$。在官方 `IsSolution` 下，`solution_stationary_sector_rank` 已由 Lean 直接推出上述像约束和整数秩结论。这里假设正时间接触和相应的谱下界。上述等式包括 $B=0$ 与谱内重数大于一的情形。

对有紧吸收尾部的连续完整实流，极限集内任意两点能用时长在 $[1,2]$ 的轨道段和任意小的跳跃连接。若两个极限点的能量不同，在中间取一个避开上述有限集的水平 $a$。紧的次水平集 $\{V\le a\}$ 经时间一映射后严格落在 $a$ 以下，并有统一余量；充分小的链跳无法穿越 $a$。矛盾。因此 $V$ 在整个极限集上取同一值。归纳过程中，不同轨道可以冻结不同输出块，每一步的 $V_j=\|W P_j\|_F^2$ 始终定义于原极限集。该论证不要求每个冻结纤维本身链传递。

**同维数归纳。** 设下一特征值为 $ν>μ$，$δ=ν-μ$，取 $Q=BB^T/μ^2$。在最低谱块冻结后，$QF=FP=B/μ$ 且 $FPF^T=Q$。沿每条轨道，$B$、$Q$ 恒定。因此把 $(A,W,M)$ 换成 $(A+δP,W+δB/μ,M+δQ)$ 后，新的滤波器仍为 $F$，两组原方程的右端均保持相同。最低特征值与下一特征值并合，输出和输入矩阵的尺寸始终相同。所有变换都在原极限集上进行；恢复新谱下界后即可继续下一步。在最后仅余一个输入特征值时，已冻结整个 $W$，由满行秩得 $M$ 也沿轨恒定，再逐次减去沿轨恒定的平移恢复原权重。[同维归纳推导](HebbianDimensionPreservingInduction.md)

**严格区间的边界。** 分离大、小反馈谱块后，在平行框架中写 $D$ 为小块、$Y$ 为相应权重。Sylvester 展开中 $D^j(D^{-1}Y)=D^{j-1}Y$ 对 $j\ge1$，从而余项可直接由 $\|Y\|$ 控制。两个带符号能量分别锁定锥形区域和衰减速度，给出 $\|Y(t)\|\le C\exp(-c e^{2t})$，这一步允许 $D$ 的条件数任意大。随后才推出 $e^{t/\tau}D(t)$ 有正定极限。快时间边界点有 $(k-r)(n-r)>0$ 个膨胀方向，其中 $r$ 是保留的秩。局部锥估计使每条平行不稳定空间的截线上最多有一个永久滞留点，由 Fubini 得零测。每个塌缩物理状态的整条框架纤维都满足该结论，再在纤维上积分才可回到原初值测度。[边界复核与截面证明](HebbianTrappedFibers.md)

## 正式目标

本次实际运行了 `tools/oma.sh check aist-hebbian-antihebbian-global-stability`，原题目标文件仍含占位证明，返回 `REJECTED: lint: forbidden: 'sorry'`。谱接触、有限驻点值、内部链、局部滞留零测和带符号能量已有单独的内核检查；这些证明各有明确的输入假设。完整实流与官方前向解之间的截断接入、矩阵历史给出的紧内谱界、所有特征空间上的递归、奇异谱框架的构造与测度坐标回拉均须在原目标中接通。此记录不计作平台验收。

### 本地复验

从项目根目录运行 `bash experiments/check_hebbian_peeling.sh`，可按依赖顺序在临时目录内从源重编本轮核心引理，输出文件 SHA-256 并对公开定理逐一检查公理。正式目标另由上面的 `oma.sh check` 命令检验。矩阵见证的确切数值和正定性见 [HebbianEndpointTraceWitness.lean](HebbianEndpointTraceWitness.lean)。第一谱块的集成定理见 [HebbianFirstSector.lean](HebbianFirstSector.lean)。

### 从前向解到完整极限路径

前面的“正式目标”段落保留了核验的先后次序。随后补上了其中的完整实流、内部谱盒和有限谱归纳。设一条官方解的正时间尾部落在正定域内的紧集。将有界初始时间段的像并入这个紧集，得到整条正半轴的紧容器。在这个紧集上，原向量场连续且有界，因此权重有统一速度界。将负时间的取值延拓为初值，在紧开拓扑的连续路径空间中作时间平移。所有平移都有相同的 Lipschitz 常数且取值于同一个紧集，Arzelà–Ascoli 给出一个紧吸收集。

路径平移本身给出完整实流。平移量趋于正无穷时，每个有界时间窗最终完全处于原解的正时间侧。场在极限路径每一点连续，故右端在紧时间窗局部一致收敛；导数极限定理推出每条极限路径在所有实时间均满足原方程。时间零处的评价把这个路径极限集满射到物理轨道的所有聚点。这些步骤已在 `HebbianPhysicalHull.lean` 中贯通了官方 `IsSolution`。

对这个极限集，反馈与单位向量的二次型在紧乘积集上达到上下界；允许这两个极值出现在不同轨道。利用全实时间历史公式和驻点方程，每一层得到提升后的输入最小特征值给出的两个下界。正定矩阵的谱定理给出有限升谱阶梯，遇到重数时一次提升整个谱空间。最后一层的输入是标量倍单位矩阵；整个前馈权重被冻结，Gram 正定性使终点反馈等于同一个标量倍单位矩阵。逐层撤销沿轨恒定的平移，得到原权重亦沿每条极限轨道恒定。详见 `HebbianOrbitFloors.lean`、`HebbianSpectralLadder.lean` 与 `HebbianCompactInduction.lean`。

较早的 20 个模块已从头重编，76 个公开定理的公理列表均通过。文件摘要与独立的原题检查状态在 [核验记录](HebbianPeelingAudit.txt) 中。

### 已核验的原始权重结论

`HebbianInteriorConclusion.cluster_equilibrium` 已经在原题的前向 `IsSolution` 和原始物理坐标上证明，对所有正维数、所有正定输入及整个允许的时间参数范围，只要轨道最终留在正定域的某个紧集内，每一个物理聚点均正定且两项原方程右端均为零。自然时间的两组真实权重速度沿整条轨道都趋于零，见 `HebbianAsymptoticRest.derivatives_tendsto_zero`。两个声明均无需投影阶梯、轨道动力系统或谱盒作为外加假设。

在原初值空间中，`HebbianEigenvolumeRest.ae_asymptotic_rest` 已由内核将紧性与上述结论接通。输入的任一特征空间若包含一个正交 $k$ 标架，则几乎处处的每个解均满足速度趋零，且每个聚点的滤波器行正交归一、张成 $k$ 维的 $A$ 不变空间。比如 $k=2$、$A=\operatorname{diag}(5,4,1,1)$，承担正交标架的是底部重根，两个主特征值彼此不同。该定理的量词没有给出选中主子空间或单点收敛。

新的[有限长度推导](HebbianInteriorFiniteLength.md)进一步给出内紧轨道的单点极限。它用真实速度控制距某个精确不变标架的距离，再以四次能量和有限个驻点能级控制尾长。整段几何估计仍是书面证明。另见[端点全空间体积论证](HebbianEndpointJointVolume.md)，其中矩阵迹余量和 Fatou 排除已分别由 Lean 核验。

### 两处测度论证的范围

端点的全空间公式已有分项核验。在原题的独立对称条目中，\(\operatorname{tr}(N^{-1}Q)\) 正好被密度 \(\det N\) 的对数导数抵消，见 [联合散度](HebbianJointDivergence.lean)。[迹余量](HebbianRidgeTrace.lean) 与 [校正散度及零测推论](HebbianJointPersistence.lean) 给出指数增长和 Fatou 步骤。最后一个定理还要求实际流的加权体积换元与多项式积分上界，这两个接口尚待接入原始轨道。

严格区间的混合秩边界另有[无冗余框架的物理坐标推导](HebbianBoundaryPhysicalChart.md)。在固定的 Grassmann 图上选光滑截面，以 \(rq\) 个参数记录输出大谱空间。谱簇内部允许重根，所有坐标的维数之和恰为原初值维数。快时间中由截面新增的项在边界点的一阶导数全为零。独立复核确认了小反馈归一化项和权重滤波项的符号。当 \(d>0\) 时可将局部滞留零测集直接拉回物理坐标。书面推导使用的正特征模见 [HebbianBoundaryUnstable.lean](HebbianBoundaryUnstable.lean)。对内点非主平衡，[HebbianNonprincipalSaddle.lean](HebbianNonprincipalSaddle.lean) 已在官方独立坐标的真正 Fréchet 雅可比中找到非零正特征方向。还须把这些局部动力学与邻域滞留估计连接，才能推出原状态空间的零测吸引域。

### 复现入口与尚缺的正式接口

- 从项目根目录执行 `bash experiments/check_hebbian_peeling.sh --interior`。本次从源重编 27 个模块、逐项核查 96 条公开定理，均只使用三项标准公理。[源码散列与核验记录](HebbianInteriorAudit.txt)
- 特征值重数子情形可用 `bash experiments/check_hebbian_peeling.sh --deps HebbianEigenvolumeRest` 重建。本次对 `ae_asymptotic_rest` 另行运行了内核及公理审计。端点迹估计和正定域内的平方根能量准则可用 `bash experiments/check_hebbian_peeling.sh --deps HebbianJointPersistence HebbianEnergyPointLimit` 核查。
- **内点单点选择。** 已证明内紧聚点均为平衡，且全条轨道速度趋零。有限长度的书面证明还有矩阵标架修正与四次能量间隙估计需要接成一条原方程定理。单独的 `point_of_energy_gap` 已处理能差在有限时间达到零的情形。
- **排除非主平衡与奇异边界。** 非主平衡的正不稳定方向已在正式初值坐标核验。局部困留仍需其余线性方向与局部非线性余项的估计。严格区间还须定义物理谱簇坐标、证明超快衰减假设及其与真实时间重参数的衔接。端点的矩阵散度与 Fatou 论证之间还须实现正密度时流的 Liouville 公式与换元。
- **正式停止条件。** 从 `open-math-agents` 目录运行 `tools/oma.sh check aist-hebbian-antihebbian-global-stability`。本次返回 `REJECTED: lint: forbidden: 'sorry'`。现有的完整书面证明、内核子定理及严格排版的 PDF 都不能替代这次目标检查。

另有同时段的[独立审阅记录](ClaudeAudit.md)，它逐式核对了 13:52 版本的 Part I、严格区间的混合秩塌缩、固定纤维端点论证及线性化。当前主稿的全空间端点论证后来单独复核；两份端点证明的适用量词相同。严格区间的物理坐标补充记录还给出了一个只用普通矩阵逆的 Cayley 截面，可以直接通过逆函数定理建立局部坐标。

### 后续接到物理坐标与有限能级的步骤

[有限能级引理](HebbianFiniteEnergyLevels.lean) 已将四次阶误差与有限长度接通。若速度趋零、正耗散控制速度平方，且沿轨道能量到某个平衡能级的误差由速度平方控制，则整条轨道有单点极限。每个时刻可取不同的平衡作比较，不需要这些选择连续。实际平衡的能级集合也已核验，见 [HebbianQuarticLevels.lean](HebbianQuarticLevels.lean)。对 $FA=NF$，有 $FA^4=N^4F$，故 $\operatorname{tr}(N^4)/8$ 属于依赖 $A,k$ 的同一显式有限集合。

端点方面，[加权变分行列式](HebbianWeightedLiouville.lean) 已证明从 $J'=LJ$ 到 $\log(\det J\det N/\det N_0)$ 的单侧导数；[加权换元](HebbianWeightedImage.lean) 在原始 Haar 测度上由单射映射的真实 Fréchet 导数得到多项式积分上界。若图像包含于初值无关的有界集合的 $s$ 倍，积分的幂次恰好是物理维数加 $k$。把这两项对接需要确认实际时间映射的导数恰好解相应变分方程。完整两点差商推导已补入[端点证明](HebbianEndpointJointVolume.md)。

在严格区间，[物理坐标微分](HebbianBoundaryChartDerivative.lean) 已核验 Sylvester 方程对每个右端唯一可解，并给出正侧重构映射微分的零核。它允许两簇内部有任意重根。局部截面的真实导数与原流在该图内的滞留零测仍须连接。这些进度均未改变正式检查的停止条件。

六个目标的并集随后从空编译目录重建，覆盖 **48 个源码模块、197 条公开定理**。其中含允许重根时的内点结论、内点非主平衡的真实不稳定方向、边界不稳定模、端点矩阵迹估计与测度推论、有限长度的点极限判据。核对了每个源码的 SHA-256 及每条定理的公理；这组计数与前面的 27 个模块有重叠。[完整核验清单](HebbianCrossAudit.txt)

端点另有一个可检验的定量结果。以原时间 $T$ 计，对任一正定域内的初值紧集 $K$，在某个 $t\ge T$ 仍发生 $\lambda_{\min}(M(t))<\lambda_{\min}(A)/4$ 的初值，其 Lebesgue 测度至多为 $C_K\exp(2pT-c_Ke^{2T})$，其中 $p=kn+k(k+1)/2+k$。证明是对时刻 $s$ 的逆迹事件做一次加权体积估计，再把矩阵下界传播到所有 $v\ge2s$。两位独立推导者核对了不等式方向及两个时标的转换。详见[端点证明末节](HebbianEndpointJointVolume.md)。

有限时流的三项新进展已有单独的内核核验。[原解的时间变换](HebbianEndpointScaledPath.lean) 在 $s=1$ 处也给出正确的单侧导数。[原坐标下向量场的真实散度](HebbianEndpointTrueDivergence.lean) 从 Fréchet 导数计算两项块迹，适用于任意不交换的 $P=N^{-1},Q=FAF^\top$。[有限时换元](HebbianFlowImage.lean) 由两点变分方程、对初值的连续依赖和 Grönwall 唯一性推出所需的导数，再应用面积公式。它本身仍量化给定解族与相应的变分解。还已分别核验有限时基本解的存在及基本解对连续系数的依赖。如何借共同截断构造实际的解族并保留 $RR^\top-N^2$，详见端点证明末节。

**单输出的正式量词已经贯通。** `HebbianRankOneLimit.official_rank_one` 直接使用官方的 `finrank (topSpace A c)=1` 和初值测度，结论给出一个统一的零测例外集，集外每个合法初值的每条官方解均趋于单个主平衡。独立核验覆盖 43 个依赖模块、157 条公开定理；其中 35 个编译对象复用了上述逐项散列核验的结果，其余 8 个重新编译。公理列表全部重新读取。[单输出源码与核验清单](HebbianRankOneAudit.txt)

[真正的端点时间导数](HebbianEndpointTimeDerivative.lean) 进一步去掉了变分解的存在与连续依赖这两项前提。给定在 $K\times[a,b]$ 上联合连续的一族缩放解，每个 $x\in K$ 的真实时间映射导数就是从恒等矩阵出发的变分基本解在 $b$ 处的取值。初值集 $K$ 无需紧。测度估计可在每个单独的有限时间窗内完成，积分时只用沿该窗的基本解，换元时只需它在右端点等于真实导数。

**所有维数的内点单点收敛已正式核验。** `HebbianCompactPointLimit.compact_interior_point_limit` 的动力学假设只要求原解在较晚时刻始终处于正定域中的一个紧集。结论是两组真实权重收敛到同一个正定平衡点。`HebbianCertifiedInterior.interior_convergence` 进一步严格满足 `ClaudeHebbianEndgame.InteriorConvergence` 的接口。证明把真实速度控制的矩阵修正、紧集上的强耗散、原四次能量在真平衡处的二阶余项和有限个四次能级接到了同一条轨道上。

由此，[任一特征空间维数至少为 $k$](HebbianEigenvolumePointLimit.lean) 时，几乎每个初值下的每一条解都收敛到单个不变行标架平衡；若最高 $k$ 个特征值相等并与第 $k+1$ 个分开，则同一文件的 `official_flat_principal` 已按原初值测度和“每一条解”的量词证明收敛到单个主平衡，允许任意输出维数。本次用冻结的源码快照重新核验了 83 个模块共 331 条公开定理，包含更新后的 `HebbianOrbitFloors.lean` 和真正的端点时间导数。[本次核验清单](HebbianAssemblyAudit.txt)

- **2026-12-01 15:08 EST，Codex。** **全维数的非主平衡排除也已核验。** [HebbianCertifiedSaddles.lean](HebbianCertifiedSaddles.lean) 把正特征方向的局部滞留零测拉回到原始的初值测度；与内点单点收敛合并后，正式目标只剩几乎处处的反馈正下界。若某个特征空间维数至少为输出数，已有的行列式估计给出这个下界，故单点极限属于主空间。这个特征空间可以在谱的底部。以 $A=\mathrm{diag}(5,4,1,1), k=2$ 为例，重复的底部特征值控制正下界，最终选中的仍是特征值 $5,4$ 的空间。[二次型推导](HebbianSingleUnstableDirection.md)；[90 模块、352 项公理核验记录](HebbianPersistenceReductionAudit.txt)。

- **2026-12-01 15:13 EST，Codex。端点全部维数、全部有外侧谱隙的输入已通过 Lean 核验。** `HebbianCertifiedEndpoint.official_endpoint` 在原始 Lebesgue 测度下构造单个零测集，覆盖同一初值的每条官方解，给出权重单点收敛、两方程平衡、正交标架及主空间选择。其 `endpoint_persistence` 本身甚至无需谱隙。有限窗真解族已由光滑截断真实构造，面积公式使用真实初值导数；有限窗之间无需兼容。冻结快照重新审计 108 个模块、456 项公开公理列表。文件 `HebbianFullEndpointAudit.txt`。统一全参数短证见 `HebbianConditionalVolume.md`，尚在组装严格区间的正式证明。

- **2026-12-01 15:21 EST · 正式验收完成。** 全部允许维数、全部外侧谱隙及全部 $0<\tau\le1/2$ 的原声明已经证明。上游原版 `tools/oma.sh check aist-hebbian-antihebbian-global-stability` 返回 `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`。实际目标为 `OMA.solution : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main`。独立 Lean 进程展开并核对相同量词及公理名单。提交格式单文件为 503718 字节，SHA-256 为 `8b123fa610e8db729c72251486751ff1450af5844f3ccf255a9af81157cea50d`，完整回执在 `experiments/HebbianOfficialAcceptance.json`。研究自动任务已停用。

独立复核另行定义了 `HebbianIndependentReview.checked : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main`，展开的全部量词及三个公理已逐项保存在验收回执。正式单文件由上游脚本从源码重新编译。验收后停止了额外的 88 模块逐项重建；这次额外运行不计入已完成的核验。

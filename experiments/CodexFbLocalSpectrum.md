# Exact sign of the off-diagonal equilibrium block

Let the selected eigenvalues in one index pair be \(a,c>0\), let \(D=a^2+ac+c^2\) and \(u=ac/D\in(0,1/3]\). Write \(x=\delta W_{12},y=\delta W_{21},z=\delta M_{12}\). At the equilibrium \(W=M=\operatorname{diag}(a,c)\) in this block, set
\[
 t=(c^2 x+a^2 y)/D,\qquad s=ax+cy,\qquad w=s/\sqrt D,\qquad e=z-t.
\]
Here \(t\) is the off-diagonal perturbation of \((WAW^\top)^{1/3}\). Both \(w,e\) vanish on the one-dimensional output-rotation direction, and parametrize the quotient.

Let \(p\) be the linearized gradient in \(W\) of \(L_0(W)=\tfrac32\operatorname{tr}(WAW^\top)^{2/3}-\operatorname{tr}(WW^\top)\), restricted to the \(12,21\) entries. Direct substitution gives
\[
 p=-2s(a,c)/D,\qquad U=(x',y')=p-2e(c/a,a/c),\qquad
 z'=-D e/(ac\tau),\qquad t'=(c^2 U_1+a^2 U_2)/D.
\]
Consequently the quadratic term of \(\dot F_b\) in this block is \(p\cdot U-2b e(z'-t')\). Its symmetric matrix in \((w,e)\) is
\[
 \begin{pmatrix}
 4(1-u)&2\sqrt{1+u}(1-bu)\\
 2\sqrt{1+u}(1-bu)&4b(2+u)+2b(1/\tau-2)/u
 \end{pmatrix}.
\]
In particular, for **every** \(a,c>0\), \(1/2\le b\le2\), \(0<\tau\le1/2\), the diagonal entries are at least \(8/3\) and \(4\) and the absolute off-diagonal entry is at most \(4/\sqrt3\). Thus the quadratic form is bounded below by \((8/3-4/\sqrt3)(w^2+e^2)>0\) away from the rotation direction. Numerical eigenvalue magnitudes depend on the choice of coordinates. The bound concerns this selected off-diagonal block; it does not cover an unselected input whose eigenvalue approaches a selected one.

At any fixed \(a/c\), the matrix depends continuously on positive \(\tau\), so the sign stays positive for at least some interval to the right of \(1/2\). For each *fixed* \(\tau>1/2\), however, its lower-right entry tends to minus infinity as \(a/c\to\infty\). This explains the large negative eigenvalues observed at high condition number without predicting a discontinuity at a fixed condition number.

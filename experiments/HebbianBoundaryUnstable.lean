import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# An expanding matrix mode at a mixed-rank boundary equilibrium

The output shape P is positive definite, and proj is the active input projector.
The disappearing-row block of the fast-time linearization acts on q-by-n
matrices by left and right multiplication. We construct a nonzero matrix
eigenvector directly from the ranks, without assuming a simultaneous
eigenbasis or supplying either factor's eigenvectors.
-/

namespace HebbianBoundaryUnstable

open Matrix

variable {q n : ℕ}

/-- The compression to the omitted input sector yields a positive eigenmode
for A in the kernel of any proper commuting orthoprojector. -/
theorem omitted_mode {A proj : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hs : proj.IsHermitian) (hi : proj*proj = proj)
    (hc : Commute A proj) (hr : proj.rank < n) :
    ∃ lam : ℝ, ∃ y : Fin n → ℝ, 0 < lam ∧ y ≠ 0 ∧ proj *ᵥ y = 0 ∧ A *ᵥ y = lam • y := by
  let Q := 1-proj
  have hQ : Q.IsHermitian := isHermitian_one.sub hs
  have hQne : Q ≠ 0 := by
    intro he
    have hone : (1 : Matrix (Fin n) (Fin n) ℝ) = proj := sub_eq_zero.mp he
    rw [← hone, Matrix.rank_one, Fintype.card_fin] at hr
    exact (lt_irrefl n) hr
  have hcomm : Commute Q A := by
    show (1-proj)*A = A*(1-proj)
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hc.eq]
  have hB : (Q*A).IsHermitian := (hQ.commute_iff hA.isHermitian).mp hcomm
  have hBne : Q*A ≠ 0 := by
    intro he
    have e := congrArg (fun L : Matrix (Fin n) (Fin n) ℝ => L*A⁻¹) he
    rw [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      Matrix.mul_one,Matrix.zero_mul] at e
    exact hQne e
  obtain ⟨y,lam,hlam,hy,hey⟩ := hB.exists_eigenvector_of_ne_zero hBne
  have hPQ : proj*Q = 0 := by
    dsimp [Q]; rw [Matrix.mul_sub,Matrix.mul_one,hi,sub_self]
  have hPy : proj *ᵥ y = 0 := by
    have h := congrArg (fun v => proj *ᵥ v) hey
    change proj *ᵥ ((Q*A) *ᵥ y) = proj *ᵥ (lam • y) at h
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul, Matrix.zero_mulVec,
      Matrix.mulVec_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hlam
  have hQy : Q *ᵥ y = y := by
    dsimp [Q]; rw [Matrix.sub_mulVec,Matrix.one_mulVec,hPy,sub_zero]
  rw [hcomm.eq, ← Matrix.mulVec_mulVec, hQy] at hey
  have hnorm : 0 < y ⬝ᵥ y := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef).dotProduct_mulVec_pos hy
  have hp := hA.dotProduct_mulVec_pos hy
  simp only [star_trivial,hey,dotProduct_smul,smul_eq_mul] at hp
  exact ⟨lam,y,pos_of_mul_pos_left hp hnorm.le,hy,hPy,hey⟩

/-- The linear map on the fast row block in the physical matrix coordinates. -/
noncomputable def fastBlock (τ : ℝ) (A proj : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin q) (Fin q) ℝ) : Module.End ℝ (Matrix (Fin q) (Fin n) ℝ) where
  toFun Z := P⁻¹ * Z * ((2:ℝ) • A - τ⁻¹ • (A * proj))
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' r _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- A nonzero rank-one mode expands with rate 2 lam δ, where lam is an
omitted input eigenvalue and δ is an eigenvalue of the inverse shape.
The omitted-sector conclusion does not require any bound on τ. -/
theorem positive_rank_one_mode {A proj : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin q) (Fin q) ℝ} (hq : 0 < q) (hP : P.PosDef)
    (hA : A.PosDef) (hs : proj.IsHermitian) (hi : proj*proj = proj)
    (hc : Commute A proj) (hr : proj.rank < n) (τ : ℝ) :
    ∃ lam δ : ℝ, ∃ y : Fin n → ℝ, ∃ x : Fin q → ℝ,
      0 < lam ∧ 0 < δ ∧ A *ᵥ y = lam • y ∧ proj *ᵥ y = 0 ∧ P⁻¹ *ᵥ x = δ • x ∧
      (fastBlock τ A proj P).HasEigenvector (δ*(2*lam)) (vecMulVec x y) := by
  obtain ⟨lam,y,hlam,hy,hPy,hAy⟩ := omitted_mode hA hs hi hc hr
  let j : Fin q := ⟨0,hq⟩
  let x : Fin q → ℝ := ⇑(hP.inv.isHermitian.eigenvectorBasis j)
  let δ := hP.inv.isHermitian.eigenvalues j
  have hx : x ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hP.inv.isHermitian.eigenvectorBasis.orthonormal.ne_zero j)
  have hPx : P⁻¹ *ᵥ x = δ • x := hP.inv.isHermitian.mulVec_eigenvectorBasis j
  have hArow : y ᵥ* A = lam • y := by rw [← Matrix.mulVec_transpose,
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,hAy]
  have hProw : y ᵥ* proj = 0 := by rw [← Matrix.mulVec_transpose,
    (Matrix.isHermitian_iff_isSymm.mp hs).eq,hPy]
  have hR : y ᵥ* ((2:ℝ) • A - τ⁻¹ • (A*proj)) = (2*lam) • y := by
    rw [Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_smul,← Matrix.vecMul_vecMul,
      hArow,Matrix.smul_vecMul,hProw,smul_zero,smul_zero,sub_zero,smul_smul]
  refine ⟨lam,δ,y,x,hlam,hP.inv.eigenvalues_pos j,hAy,hPy,hPx,?_,?_⟩
  · apply Module.End.mem_eigenspace_iff.mpr
    change P⁻¹ * vecMulVec x y * _ = _
    rw [Matrix.mul_vecMulVec,hPx,Matrix.vecMulVec_mul,hR,
      Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul]
  · obtain ⟨i,hi'⟩ := Function.ne_iff.mp hx
    obtain ⟨l,hl'⟩ := Function.ne_iff.mp hy
    intro he
    exact (mul_ne_zero hi' hl') (congrArg (fun Z : Matrix (Fin q) (Fin n) ℝ => Z i l) he)

/-- A mixed-rank endpoint has a positive eigenvalue for the actual linear
endomorphism on the disappearing-row variables. -/
theorem positive_eigenvalue {A proj : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin q) (Fin q) ℝ} (hq : 0 < q) (hP : P.PosDef)
    (hA : A.PosDef) (hs : proj.IsHermitian) (hi : proj*proj = proj)
    (hc : Commute A proj) (hr : proj.rank < n) (τ : ℝ) :
    ∃ ν : ℝ, 0 < ν ∧ (fastBlock τ A proj P).HasEigenvalue ν := by
  obtain ⟨lam,δ,_,_,hlam,hδ,_,_,_,h⟩ := positive_rank_one_mode hq hP hA hs hi hc hr τ
  exact ⟨_,mul_pos hδ (mul_pos zero_lt_two hlam),Module.End.hasEigenvalue_of_hasEigenvector h⟩

/-- On the witness line the linearized ODE has an exact solution and its
unit-time multiplier is strictly greater than one. -/
theorem expanding_linear_solution {A proj : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin q) (Fin q) ℝ} (hq : 0 < q) (hP : P.PosDef)
    (hA : A.PosDef) (hs : proj.IsHermitian) (hi : proj*proj = proj)
    (hc : Commute A proj) (hr : proj.rank < n) (τ : ℝ) :
    ∃ ν : ℝ, ∃ Z : Matrix (Fin q) (Fin n) ℝ, Z ≠ 0 ∧ 1 < Real.exp ν ∧
      ∀ s : ℝ, HasDerivAt (fun u => Matrix.of.symm (Real.exp (ν*u) • Z))
        (Matrix.of.symm (fastBlock τ A proj P (Real.exp (ν*s) • Z))) s := by
  obtain ⟨ν,hν,hev⟩ := positive_eigenvalue hq hP hA hs hi hc hr τ
  obtain ⟨Z,hZ⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hev
  refine ⟨ν,Z,hZ.2,Real.one_lt_exp_iff.mpr hν,?_⟩
  intro s
  rw [map_smul, hZ.apply_eq_smul, smul_smul]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [Matrix.of_symm_apply, Matrix.smul_apply, smul_eq_mul, id_eq, mul_one] using
    ((((hasDerivAt_id s).const_mul ν).exp).mul_const (Z i j))

/-- At an active equilibrium the projector assumptions follow from the two
filter equations. Only the number of active rows r<n and the existence of
a disappearing row q>0 are used to obtain a positive eigenvalue. -/
theorem positive_mode_at_active_equilibrium {r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin r) (Fin r) ℝ}
    {P : Matrix (Fin q) (Fin q) ℝ} (hq : 0 < q) (hr : r < n)
    (hP : P.PosDef) (hA : A.PosDef) (hB : B.PosDef)
    (F : Matrix (Fin r) (Fin n) ℝ) (hF : F*A = B*F) (hcov : F*A*Fᵀ = B) (τ : ℝ) :
    ∃ ν : ℝ, 0 < ν ∧ (fastBlock τ A (Fᵀ*F) P).HasEigenvalue ν := by
  have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hFF : F*Fᵀ = 1 := by
    rw [hF, Matrix.mul_assoc] at hcov
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => B⁻¹*M) hcov
    change B⁻¹*(B*(F*Fᵀ)) = B⁻¹*B at h
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdet, Matrix.one_mul] at h
  have hs : (Fᵀ*F).IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    change (Fᵀ*F)ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hi : (Fᵀ*F)*(Fᵀ*F) = Fᵀ*F := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, hFF,Matrix.one_mul]
  have hFt := congrArg Matrix.transpose hF
  simp only [Matrix.transpose_mul,(Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,
    (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq] at hFt
  have hc : Commute A (Fᵀ*F) := by
    show A*(Fᵀ*F) = (Fᵀ*F)*A
    rw [← Matrix.mul_assoc,hFt,Matrix.mul_assoc,← hF,← Matrix.mul_assoc]
  exact positive_eigenvalue hq hP hA hs hi hc
    (((Matrix.rank_mul_le_right _ _).trans F.rank_le_height).trans_lt hr) τ

end HebbianBoundaryUnstable

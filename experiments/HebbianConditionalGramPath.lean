import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Derivatives and coercivity of the signed Gram matrix on a finite time window. -/
namespace HebbianConditionalGramPath
open Matrix Set

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

noncomputable def weightedGram (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ) :
    Matrix ι ι ℝ := Xᵀ*X-τ • (Yᵀ*Y)

noncomputable def gramVelocity (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ)
    (U : Matrix κ ι ℝ) (V : Matrix η ι ℝ) : Matrix ι ι ℝ :=
  Uᵀ*X+Xᵀ*U-τ • (Vᵀ*Y+Yᵀ*V)

omit [Fintype ι] in
theorem gram_isHermitian (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ) :
    (weightedGram τ X Y).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  simp only [Matrix.IsSymm,weightedGram,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_mul,Matrix.transpose_transpose]

omit [Fintype ι] in
theorem velocity_isHermitian (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ)
    (U : Matrix κ ι ℝ) (V : Matrix η ι ℝ) : (gramVelocity τ X Y U V).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  simp only [Matrix.IsSymm,gramVelocity,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [add_comm (Xᵀ*U),add_comm (Yᵀ*V)]

theorem gram_quad (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (weightedGram τ X Y *ᵥ v) =
      ((X*ᵥv) ⬝ᵥ (X*ᵥv))-τ*((Y*ᵥv) ⬝ᵥ (Y*ᵥv)) := by
  simp only [weightedGram,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,smul_eq_mul]

theorem velocity_quad (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ)
    (U : Matrix κ ι ℝ) (V : Matrix η ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (gramVelocity τ X Y U V *ᵥ v) =
      2*((X*ᵥv) ⬝ᵥ (U*ᵥv))-τ*(2*((Y*ᵥv) ⬝ᵥ (V*ᵥv))) := by
  simp only [gramVelocity,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_add,dotProduct_smul,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec,smul_eq_mul]
  rw [dotProduct_comm (U*ᵥv) (X*ᵥv),dotProduct_comm (V*ᵥv) (Y*ᵥv)]
  ring

omit [Fintype ι] in
private theorem square_entries {X : ℝ → Matrix κ ι ℝ} {U : Matrix κ ι ℝ}
    {S : Set ℝ} {t : ℝ}
    (hx : ∀ i j, HasDerivWithinAt (fun s => X s i j) (U i j) S t) (i j : ι) :
    HasDerivWithinAt (fun s => ((X s)ᵀ*(X s)) i j) ((Uᵀ*X t+(X t)ᵀ*U) i j) S t := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun l _ => (hx l i).mul (hx l j)

omit [Fintype ι] in
/-- An entrywise derivative on an arbitrary set, including either endpoint. -/
theorem gram_entries_deriv (τ : ℝ) {X : ℝ → Matrix κ ι ℝ} {Y : ℝ → Matrix η ι ℝ}
    {U : Matrix κ ι ℝ} {V : Matrix η ι ℝ} {S : Set ℝ} {t : ℝ}
    (hx : ∀ i j, HasDerivWithinAt (fun s => X s i j) (U i j) S t)
    (hy : ∀ i j, HasDerivWithinAt (fun s => Y s i j) (V i j) S t) (i j : ι) :
    HasDerivWithinAt (fun s => weightedGram τ (X s) (Y s) i j)
      (gramVelocity τ (X t) (Y t) U V i j) S t :=
  (square_entries hx i j).sub ((square_entries hy i j).const_mul τ)

variable {G H : ℝ → Matrix ι ι ℝ} {T t : ℝ}

/-- Scalar comparison for each fixed initial variation. -/
theorem exponential_quad_lower
    (hd : ∀ s ∈ Icc 0 T, ∀ i j, HasDerivWithinAt (fun u => G u i j) (H s i j) (Icc 0 T) s)
    (hshift : ∀ s ∈ Icc 0 T, (H s+(4:ℝ) • G s).PosSemidef)
    (ht : t ∈ Icc 0 T) (v : ι → ℝ) :
    v ⬝ᵥ (G 0 *ᵥ v) ≤ Real.exp (4*t)*(v ⬝ᵥ (G t *ᵥ v)) := by
  let f (s : ℝ) := v ⬝ᵥ (G s *ᵥ v)
  let g (s : ℝ) := v ⬝ᵥ (H s *ᵥ v)
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt f (g s) (Icc 0 T) s := by
    dsimp only [f,g,Matrix.mulVec,dotProduct]
    apply HasDerivWithinAt.fun_sum
    intro i _
    apply HasDerivWithinAt.const_mul
    apply HasDerivWithinAt.fun_sum
    intro j _
    exact (hd s hs i j).mul_const _
  have hq (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ g s + 4*f s := by
    simpa only [f,g,star_trivial,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
      smul_eq_mul] using (hshift s hs).dotProduct_mulVec_nonneg v
  have hder (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt (fun u => Real.exp (4*u)*f u)
      (Real.exp (4*s)*(g s+4*f s)) (Icc 0 T) s := by
    apply ((((hasDerivWithinAt_id s (Icc 0 T)).const_mul 4).exp).mul (hf s hs)).congr_deriv
    dsimp
    ring
  have hm : MonotoneOn (fun u => Real.exp (4*u)*f u) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hder s hs).continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).mono interior_subset)
      (fun s hs => mul_nonneg (Real.exp_pos _).le (hq s (interior_subset hs)))
  simpa only [f,mul_zero,Real.exp_zero,one_mul] using hm (show (0:ℝ) ∈ Icc 0 T from
    ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1

/-- Positive initial Gram data and the shifted differential inequality imply
positive definiteness throughout, even if T=0. -/
theorem posDef_of_shifted_nonneg (h0 : (G 0).PosDef)
    (hsym : ∀ s ∈ Icc 0 T, (G s).IsHermitian)
    (hd : ∀ s ∈ Icc 0 T, ∀ i j, HasDerivWithinAt (fun u => G u i j) (H s i j) (Icc 0 T) s)
    (hshift : ∀ s ∈ Icc 0 T, (H s+(4:ℝ) • G s).PosSemidef)
    (ht : t ∈ Icc 0 T) : (G t).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hsym t ht)
  intro v hv
  have h := exponential_quad_lower hd hshift ht v
  have hpos := h0.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos ⊢
  exact pos_of_mul_pos_right (hpos.trans_le h) (Real.exp_pos _).le

#print axioms gram_quad
#print axioms velocity_quad
#print axioms gram_entries_deriv
#print axioms exponential_quad_lower
#print axioms posDef_of_shifted_nonneg

end HebbianConditionalGramPath

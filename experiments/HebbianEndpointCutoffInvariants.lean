import HebbianEndpointSecant

namespace HebbianEndpointCutoffInvariants

open Matrix Set
open HebbianEndpointSecant (Mat)

variable {k n : ℕ} {a b : ℝ}

private theorem nondecreasing {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, 0 ≤ g t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hp t (interior_subset ht))

private theorem constant_of_zero {f : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : f t = f a := by
  have ha : a ∈ Icc a b := ⟨le_rfl,ht.1.trans ht.2⟩
  have hm := nondecreasing hd (fun _ _ => le_rfl)
  have hn := nondecreasing (f := fun s => -(f s)) (g := fun _ => 0)
    (fun s hs => by apply (hd s hs).neg.congr_deriv; exact neg_zero) (fun _ _ => le_rfl)
  exact le_antisymm (neg_le_neg_iff.mp (hn ha ht ht.1)) (hm ha ht ht.1)

/-- A matrix path with positive semidefinite velocity has positive semidefinite increments.
No symmetry of the path is imposed: symmetry of each increment follows from its derivative. -/
theorem psd_increment {N V : ℝ → Mat k k}
    (hn : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => N s i j) (V t i j) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, (V t).PosSemidef)
    {t : ℝ} (ht : t ∈ Icc a b) : (N t - N a).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    have hh := constant_of_zero (f := fun s => N s j i - N s i j) (a:=a) (b:=b)
      (fun s hs => by
        have he : V s j i = V s i j := congrFun (congrFun
          (Matrix.isHermitian_iff_isSymm.mp (hv s hs).isHermitian).eq i) j
        apply ((hn s hs j i).sub (hn s hs i j)).congr_deriv
        rw [he, sub_self]) ht
    simp only [Matrix.transpose_apply, Matrix.sub_apply]
    linarith only [hh]
  · intro v
    have hd (s : ℝ) (hs : s ∈ Icc a b) :
        HasDerivWithinAt (fun u => star v ⬝ᵥ (N u *ᵥ v)) (star v ⬝ᵥ (V s *ᵥ v)) (Icc a b) s := by
      unfold Matrix.mulVec dotProduct
      apply HasDerivWithinAt.fun_sum
      intro i _
      apply HasDerivWithinAt.const_mul
      apply HasDerivWithinAt.fun_sum
      intro j _
      exact (hn s hs i j).mul_const _
    have h := nondecreasing hd (fun s hs => (hv s hs).dotProduct_mulVec_nonneg v)
    simpa only [Matrix.sub_mulVec, dotProduct_sub,sub_nonneg] using
      (h (show a ∈ Icc a b from ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1)

private theorem product_entry {i j l : ℕ} {U : ℝ → Mat i j} {V : ℝ → Mat j l}
    {P : Mat i j} {Q : Mat j l} {t : ℝ}
    (hp : ∀ i j, HasDerivWithinAt (fun s => U s i j) (P i j) (Icc a b) t)
    (hq : ∀ i j, HasDerivWithinAt (fun s => V s i j) (Q i j) (Icc a b) t) (c d) :
    HasDerivWithinAt (fun s => (U s * V s) c d) ((P*V t+U t*Q) c d) (Icc a b) t := by
  simp only [Matrix.mul_apply,Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro r _
  exact (hp c r).mul (hq r d)

variable {R : ℝ → Mat k n} {N : ℝ → Mat k k} {A : Mat n n} {χ : ℝ → ℝ}

noncomputable def response (N : ℝ → Mat k k) (R : ℝ → Mat k n) (t : ℝ) := (N t)⁻¹ * R t

/-- Feedback stays above its initial value and positive definite for the cutoff dynamics.
There is no prior invertibility requirement after the initial time. -/
theorem feedback_gain (hA : A.PosSemidef) (h0 : (N a).PosDef)
    (hχ : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hn : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => N s i j)
      ((χ t • (response N R t * A * (response N R t)ᵀ)) i j) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : (N t - N a).PosSemidef ∧ (N t).PosDef := by
  have hv (s : ℝ) (hs : s ∈ Icc a b) :
      (χ s • (response N R s * A * (response N R s)ᵀ)).PosSemidef := by
    apply PosSemidef.smul _ (hχ s hs)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same (response N R s)
  have h := psd_increment hn hv ht
  exact ⟨h,by simpa only [sub_add_cancel] using h0.posSemidef_add h⟩

/-- The joint cutoff only changes the speed. The exact endpoint Gram defect is constant
on the entire finite horizon from any SPD initial feedback. -/
theorem defect_constant (hA : A.PosSemidef) (h0 : (N a).PosDef)
    (hχ : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hr : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => R s i j)
      ((χ t • (response N R t * A)) i j) (Icc a b) t)
    (hn : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => N s i j)
      ((χ t • (response N R t * A * (response N R t)ᵀ)) i j) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    R t*(R t)ᵀ-N t*N t = R a*(R a)ᵀ-N a*N a := by
  ext i j
  apply constant_of_zero (f := fun u => (R u*(R u)ᵀ-N u*N u) i j) (t:=t) (b:=b) _ ht
  intro s hs
  have hy := (feedback_gain hA h0 hχ hn hs).2
  let F := response N R s
  have he : N s * F = R s := by
    dsimp only [F,response]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hy.isUnit),
      Matrix.one_mul]
  let P := χ s • (F*A)
  let Q := χ s • (F*A*Fᵀ)
  have hprod : P*(R s)ᵀ + R s*Pᵀ = Q*N s + N s*Q := by
    rw [← he]
    simp only [P,Q,Matrix.transpose_mul,Matrix.transpose_smul,
      (Matrix.isHermitian_iff_isSymm.mp hy.isHermitian).eq,
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  have h1 := product_entry (U:=R) (V:=fun u => (R u)ᵀ) (Q:=Pᵀ)
    (hr s hs) (fun i j => hr s hs j i) i j
  have h2 := product_entry (hn s hs) (hn s hs) i j
  have h := h1.sub h2
  change HasDerivWithinAt _ (((P*(R s)ᵀ+R s*Pᵀ) i j)-((Q*N s+N s*Q) i j)) _ _ at h
  apply h.congr_deriv
  rw [hprod,sub_self]

open OMA.S_aist_hebbian_antihebbian_global_stability (symOf UT)
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (scaledField filterAt)

/-- Invariants of a cutoff solution in the physical upper-triangular coordinates. -/
theorem packed_invariants {z : ℝ → State k n}
    (hA : A.PosSemidef) (h0 : (symOf (z a).2).PosDef)
    (hχ : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (χ t • scaledField A (z t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (symOf (z t).2 - symOf (z a).2).PosSemidef ∧ (symOf (z t).2).PosDef ∧
    Matrix.of (z t).1 * (Matrix.of (z t).1)ᵀ - symOf (z t).2 * symOf (z t).2 =
    Matrix.of (z a).1 * (Matrix.of (z a).1)ᵀ - symOf (z a).2 * symOf (z a).2 := by
  let R (s : ℝ) := Matrix.of (z s).1
  let N (s : ℝ) := symOf (z s).2
  have hr (s) (hs : s ∈ Icc a b) (i j) : HasDerivWithinAt (fun u => R u i j)
      ((χ s • (response N R s * A)) i j) (Icc a b) s :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hz s hs).fst i) j
  have hn (s) (hs : s ∈ Icc a b) (i j) : HasDerivWithinAt (fun u => N u i j)
      ((χ s • (response N R s * A * (response N R s)ᵀ)) i j) (Icc a b) s := by
    let F := filterAt (z s)
    have hsym : (F * A * Fᵀ).IsSymm := by
      change (F*A*Fᵀ)ᵀ = _
      simp [Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,
        Matrix.mul_assoc]
    by_cases hij : i ≤ j
    · simp only [N,symOf,Matrix.of_apply,hij,reduceDIte]
      exact hasDerivWithinAt_pi.mp (hz s hs).snd ⟨(i,j),hij⟩
    · simp only [N,symOf,Matrix.of_apply,hij,reduceDIte]
      have hd := hasDerivWithinAt_pi.mp (hz s hs).snd ⟨(j,i),(le_total i j).resolve_left hij⟩
      change HasDerivWithinAt _ (χ s * (F*A*Fᵀ) j i) _ _ at hd
      rw [hsym.apply i j] at hd
      exact hd
  have hg := feedback_gain hA h0 hχ hn ht
  exact ⟨hg.1,hg.2,defect_constant hA h0 hχ hr hn ht⟩

end HebbianEndpointCutoffInvariants

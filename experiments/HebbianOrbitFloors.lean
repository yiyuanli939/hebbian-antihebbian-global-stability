import HebbianCompleteHistoryODE
import HebbianBoxExtrema
import HebbianCompactRayleigh
import Mathlib.Dynamics.Flow

/-!
# The two feedback extrema on a compact family of complete Hebbian trajectories

The extrema can belong to different trajectories in the same invariant set.
Testing at positive time on a predecessor keeps both max and min contacts
inside the domain of the derivative supplied by the official ODE predicate.
-/

namespace HebbianOrbitFloors

open OMA.S_aist_hebbian_antihebbian_global_stability
open Matrix Set
open scoped MatrixOrder Topology

variable {k n : ℕ}

/-- Squaring a positive matrix preserves bounds by nonnegative scalars.
The commuting products here involve only the original matrix and scalar
identities, so no operator-monotonicity claim for squaring is needed. -/
theorem feedback_square_box {B : Matrix (Fin k) (Fin k) ℝ} {a b : ℝ}
    (hp : B.PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : (B - a • 1).PosSemidef) (hU : (b • 1 - B).PosSemidef) :
    (B * B - a^2 • 1).PosSemidef ∧ (b^2 • 1 - B*B).PosSemidef := by
  have idL : (B - a • 1) * (B + a • 1) = B*B - a^2 • 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  have commL : Commute (B-a • 1) (B+a • 1) := by
    show _ * _ = _ * _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  have idU : (b • 1 - B) * (b • 1 + B) = b^2 • 1 - B*B := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  have commU : Commute (b • 1-B) (b • 1+B) := by
    show _ * _ = _ * _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  rw [← idL, ← idU]
  exact ⟨(Commute.mul_nonneg hL.nonneg (hp.add (PosSemidef.one.smul ha)).nonneg commL).posSemidef,
    (Commute.mul_nonneg hU.nonneg ((PosSemidef.one.smul hb).add hp).nonneg commU).posSemidef⟩

private theorem weaken_box (B : Matrix (Fin k) (Fin k) ℝ) {a b l u : ℝ}
    (hl : l ≤ a) (hu : b ≤ u) (hlo : (B - a • 1).PosSemidef) (hhi : (b • 1 - B).PosSemidef) :
    (B - l • 1).PosSemidef ∧ (u • 1 - B).PosSemidef := by
  have el : B - l • 1 = (B - a • 1) + (a-l) • 1 := by
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  have eu : u • 1 - B = (b • 1 - B) + (u-b) • 1 := by
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  rw [el, eu]
  exact ⟨hlo.add (PosSemidef.one.smul (sub_nonneg.mpr hl)), hhi.add (PosSemidef.one.smul (sub_nonneg.mpr hu))⟩

variable {X : Type*} [TopologicalSpace X]

private theorem rayleigh_rhs (φ : Flow ℝ X) (W : X → Matrix (Fin k) (Fin n) ℝ)
    (M : X → Matrix (Fin k) (Fin k) ℝ) {K : Set X} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsol : ∀ x ∈ K, IsSolution τ A
      (fun s => Matrix.of.symm (W (φ s x))) (fun s => Matrix.of.symm (M (φ s x))))
    (hInv : ∀ x ∈ K, ∀ s : ℝ, φ s x ∈ K)
    {x : X} (hx : x ∈ K) (v : Fin k → ℝ) :
    HasDerivAt (fun s => v ⬝ᵥ (M (φ s (φ (-1) x)) *ᵥ v))
      (v ⬝ᵥ (rhsM τ A (W x) (M x) *ᵥ v)) 1 := by
  have h := (hsol _ (hInv _ hx (-1)) 1 (by norm_num)).2.2
  have he : φ 1 (φ (-1) x) = x := by rw [← φ.map_add]; simp
  beta_reduce at h
  rw [he] at h
  have h' : HasDerivWithinAt (fun s => (M (φ s (φ (-1) x)) : Fin k → Fin k → ℝ))
      (rhsM τ A (W x) (M x) : Fin k → Fin k → ℝ) (Ici 0) 1 := h
  have hentry : ∀ i j, HasDerivWithinAt (fun s => M (φ s (φ (-1) x)) i j)
      (rhsM τ A (W x) (M x) i j) (Ici 0) 1 :=
    fun i j => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h' i) j
  have hsum : HasDerivWithinAt (fun s => ∑ i, v i * ∑ j, M (φ s (φ (-1) x)) i j * v j)
      (∑ i, v i * ∑ j, rhsM τ A (W x) (M x) i j * v j) (Ici 0) 1 :=
    HasDerivWithinAt.fun_sum fun i _ =>
      (HasDerivWithinAt.fun_sum fun j _ => (hentry i j).mul_const (v j)).const_mul (v i)
  exact HasDerivWithinAt.hasDerivAt (s := Ici 0) hsum (Ici_mem_nhds (by norm_num))

/-- On a compact invariant family, Rayleigh attaining vectors and the
official forward ODE suffice for the sharp two-sided feedback and Gram boxes. -/
theorem orbit_boxes_of_attained_extrema (φ : Flow ℝ X) {K : Set X} (hK : IsCompact K)
    (hInv : ∀ x ∈ K, ∀ s : ℝ, φ s x ∈ K)
    (W : X → Matrix (Fin k) (Fin n) ℝ) (M : X → Matrix (Fin k) (Fin k) ℝ)
    (hW : ContinuousOn W K) (hM : ContinuousOn M K)
    {τ μ H a b : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hμ : 0 ≤ μ) (hH : 0 ≤ H)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hAlo : (A - μ • 1).PosSemidef) (hAhi : (H • 1 - A).PosSemidef)
    (hsol : ∀ x ∈ K, IsSolution τ A
      (fun s => Matrix.of.symm (W (φ s x))) (fun s => Matrix.of.symm (M (φ s x))))
    (ha : 0 < a) (hbox : ∀ x ∈ K, (M x - a • 1).PosSemidef ∧ (b • 1 - M x).PosSemidef)
    (hmin : ∃ x ∈ K, ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M x *ᵥ v = a • v)
    (hmax : ∃ x ∈ K, ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M x *ᵥ v = b • v) :
    ∀ x ∈ K, (M x - μ • 1).PosSemidef ∧ (H • 1 - M x).PosSemidef ∧
      (W x * (W x)ᵀ - μ^2 • 1).PosSemidef ∧ (H^2 • 1 - W x * (W x)ᵀ).PosSemidef := by
  obtain ⟨xL,hxL,vL,hnL,heL⟩ := hmin
  obtain ⟨xU,hxU,vU,hnU,heU⟩ := hmax
  have pd (x) (hx : x ∈ K) : (M x).PosDef := by
    simpa only [φ.map_zero_apply, Matrix.of.apply_symm_apply] using (hsol x hx 0 le_rfl).1
  have ab : a ≤ b := by
    have q := (hbox xL hxL).2.dotProduct_mulVec_nonneg vL
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, heL, hnL, mul_one, sub_nonneg] using q
  have initG (x) (hx : x ∈ K) :
      (W x * (W x)ᵀ - a^2 • 1).PosSemidef ∧ (b^2 • 1 - W x * (W x)ᵀ).PosSemidef := by
    let V (s : ℝ) := Matrix.of.symm (W (φ s x))
    let N (s : ℝ) := Matrix.of.symm (M (φ s x))
    have rest (s : ℝ) : IsSolution τ A (fun u => V (s+u)) (fun u => N (s+u)) := by
      have eqflow (u : ℝ) : φ (s+u) x = φ u (φ s x) := by rw [add_comm, φ.map_add]
      simpa only [V,N,eqflow] using hsol _ (hInv _ hx s)
    have sqbounds (s : ℝ) := feedback_square_box (pd _ (hInv _ hx s)).posSemidef ha.le
      (ha.le.trans ab) (hbox _ (hInv _ hx s)).1 (hbox _ (hInv _ hx s)).2
    have hb (v : Fin k → ℝ) : ∃ R : ℝ, ∀ s, |star v ⬝ᵥ
        (HebbianCone.defect τ (Matrix.of (V s)) (Matrix.of (N s)) *ᵥ v)| ≤ R := by
      let e (y : X) := |star v ⬝ᵥ (HebbianCone.defect τ (W y) (M y) *ᵥ v)|
      have hc : ContinuousOn e K := by
        unfold e HebbianCone.defect Matrix.mulVec dotProduct
        fun_prop
      obtain ⟨y,_,hy⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hc
      exact ⟨e y, fun s => hy (hInv _ hx s)⟩
    have hg := HebbianCompleteHistory.gram_box_of_translated_solutions hτ hhalf hA V N rest
      (fun s => (sqbounds s).1) (fun s => (sqbounds s).2) hb 0
    simpa only [V,φ.map_zero_apply, Matrix.of.apply_symm_apply] using hg
  have extreme (x) (hx : x ∈ K) (v : Fin k → ℝ) {m : ℝ}
      (he : M x *ᵥ v = m • v)
      (h : (∀ y ∈ K, (M y - m • 1).PosSemidef) ∨ (∀ y ∈ K, (m • 1 - M y).PosSemidef)) :
      v ⬝ᵥ (rhsM τ A (W x) (M x) *ᵥ v) = 0 := by
    let f (s : ℝ) := v ⬝ᵥ (M (φ s (φ (-1) x)) *ᵥ v)
    have h1 : f 1 = m*(v ⬝ᵥ v) := by
      dsimp [f]; rw [← φ.map_add]; simp [he, dotProduct_smul]
    have hy (s : ℝ) : φ s (φ (-1) x) ∈ K := hInv _ (hInv x hx _) _
    obtain hlo|hhi := h
    · have hmin : IsMinOn f univ 1 := by
        intro s _
        change f 1 ≤ f s
        rw [h1]
        have hg := (hlo _ (hy s)).dotProduct_mulVec_nonneg v
        simpa only [f, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hg
      exact hmin.isLocalMin (by simp) |>.hasDerivAt_eq_zero (rayleigh_rhs φ W M hsol hInv hx v)
    · have hmax : IsMaxOn f univ 1 := by
        intro s _
        change f s ≤ f 1
        rw [h1]
        have hg := (hhi _ (hy s)).dotProduct_mulVec_nonneg v
        simpa only [f, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hg
      exact hmax.isLocalMax (by simp) |>.hasDerivAt_eq_zero (rayleigh_rhs φ W M hsol hInv hx v)
  have nz (v : Fin k → ℝ) (hn : v ⬝ᵥ v = 1) : v ≠ 0 := by
    rintro rfl; simp at hn
  have low := HebbianBoxExtrema.min_at_stationary_compression (W xL) hτ (pd xL hxL) heL
    (nz vL hnL) hμ hAlo (extreme xL hxL vL heL (.inl fun y hy => (hbox y hy).1))
    (by simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
          (initG xL hxL).1.dotProduct_mulVec_nonneg vL)
  have high := HebbianBoxExtrema.max_at_stationary_compression (W xU) hτ (pd xU hxU) heU
    (nz vU hnU) hH hAhi (extreme xU hxU vU heU (.inr fun y hy => (hbox y hy).2))
    (by simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
          (initG xU hxU).2.dotProduct_mulVec_nonneg vU)
  intro x hx
  have hfb := weaken_box (M x) low high (hbox x hx).1 (hbox x hx).2
  have hg := weaken_box (W x * (W x)ᵀ) (sq_le_sq' (by linarith) low)
    (sq_le_sq' (by linarith) high) (initG x hx).1 (initG x hx).2
  exact ⟨hfb.1,hfb.2,hg⟩

/-- The full sharp spectral boxes on any nonempty compact invariant family
of interior solutions. The extrema and their witnesses are supplied by
compactness; they need not be provided or lie on the same orbit. -/
theorem compact_invariant_orbit_boxes (φ : Flow ℝ X) {K : Set X} (hK : IsCompact K)
    (hk : 0 < k) (hne : K.Nonempty) (hInv : ∀ x ∈ K, ∀ s : ℝ, φ s x ∈ K)
    (W : X → Matrix (Fin k) (Fin n) ℝ) (M : X → Matrix (Fin k) (Fin k) ℝ)
    (hW : ContinuousOn W K) (hM : ContinuousOn M K)
    {τ μ H : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hμ : 0 ≤ μ) (hH : 0 ≤ H)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hAlo : (A - μ • 1).PosSemidef) (hAhi : (H • 1 - A).PosSemidef)
    (hsol : ∀ x ∈ K, IsSolution τ A
      (fun s => Matrix.of.symm (W (φ s x))) (fun s => Matrix.of.symm (M (φ s x)))) :
    ∀ x ∈ K, (M x - μ • 1).PosSemidef ∧ (H • 1 - M x).PosSemidef ∧
      (W x * (W x)ᵀ - μ^2 • 1).PosSemidef ∧ (H^2 • 1 - W x * (W x)ᵀ).PosSemidef := by
  have pd (x) (hx : x ∈ K) : (M x).PosDef := by
    simpa only [φ.map_zero_apply, Matrix.of.apply_symm_apply] using (hsol x hx 0 le_rfl).1
  obtain ⟨a,b,ha,hbox,hmin,hmax⟩ := HebbianCompactRayleigh.compact_extrema hk hK hne hM pd
  exact orbit_boxes_of_attained_extrema φ hK hInv W M hW hM hτ hhalf hμ hH hA
    hAlo hAhi hsol ha hbox hmin hmax

end HebbianOrbitFloors

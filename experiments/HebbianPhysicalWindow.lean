import HebbianPhysicalTimeDerivative
import HebbianGlobalBounds

/-! Finite physical-time windows obtained by retaining exactly the trajectories
of a single smooth cutoff that stay inside a compact positive tube. -/
namespace HebbianPhysicalWindow

open Matrix Set Metric Filter
open scoped Topology NNReal Matrix.Norms.Elementwise
open HebbianPhysicalPullback (State upper state field)
open HebbianEndpointSecant (Mat)
open HebbianEndpointTube (tube)
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf IsSolution)

section Trapped
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- All cutoff trajectories that stay in the designated tube for the full window. -/
def staying (φ : E → ℝ → E) (r : ℝ≥0) (D : Set E) (T : ℝ) : Set E :=
  {x | x ∈ closedBall 0 r ∧ ∀ t ∈ Icc 0 T, φ x t ∈ D}

private theorem compact_staying {r : ℝ≥0} {D : Set E} (hD : IsClosed D) {T : ℝ}
    {φ : E → ℝ → E} (hφ : ContinuousOn φ.uncurry (closedBall 0 r ×ˢ Icc 0 T)) :
    IsCompact (staying φ r D T) := by
  let B : Set E := closedBall 0 r
  have ht (t : Icc 0 T) : IsClosed (B ∩ (fun x => φ x t) ⁻¹' D) := by
    apply ContinuousOn.preimage_isClosed_of_isClosed _ isClosed_closedBall hD
    exact hφ.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,t.2⟩)
  have he : staying φ r D T = B ∩ ⋂ t : Icc 0 T, (B ∩ (fun x => φ x t) ⁻¹' D) := by
    ext x
    constructor
    · rintro ⟨hx,hstay⟩
      exact ⟨hx,mem_iInter.mpr fun t => ⟨hx,hstay t t.2⟩⟩
    · rintro ⟨hx,hstay⟩
      exact ⟨hx,fun t h => (mem_iInter.mp hstay ⟨t,h⟩).2⟩
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_iInter ht)

omit [FiniteDimensional ℝ E] in
private theorem unique_cutoff {F : E → E} {L : ℝ≥0} (hL : LipschitzWith L F)
    {f g : ℝ → E} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (F (f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (F (g t)) (Icc 0 T) t)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  have hright {u : ℝ → E} (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F (u t)) (Icc 0 T) t)
      (t) (ht : t ∈ Ico 0 T) : HasDerivWithinAt u (F (u t)) (Ici t) t := by
    apply (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs hs'
    exact ⟨ht.1.trans hs,hs'.le⟩
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ) (v:=fun _ => F)
    (fun _ _ => hL.lipschitzOnWith) (fun t ht => (hf t ht).continuousWithinAt)
    (hright hf) (fun _ _ => mem_univ _) (fun t ht => (hg t ht).continuousWithinAt)
    (hright hg) (fun _ _ => mem_univ _) h0

/-- A measurable retained domain, an actual jointly continuous solution family there,
and matching of every true trajectory that stays in the tube. -/
theorem retained_family {T : ℝ} (hT : 0 ≤ T) (r : ℝ≥0) {D U : Set E}
    (hD : IsCompact D) (hU : IsOpen U) (hsub : D ⊆ U) {F : E → E} (hF : ContDiffOn ℝ 1 F U) :
    ∃ φ : E → ℝ → E, IsCompact (staying φ r D T) ∧
      ContinuousOn φ.uncurry (staying φ r D T ×ˢ Icc 0 T) ∧
      (∀ x ∈ staying φ r D T, φ x 0 = x ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (φ x) (F (φ x t)) (Icc 0 T) t) ∧
      ∀ g : ℝ → E, g 0 ∈ closedBall 0 r → (∀ t ∈ Icc 0 T, g t ∈ D) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt g (F (g t)) (Icc 0 T) t) →
        g 0 ∈ staying φ r D T ∧ EqOn g (φ (g 0)) (Icc 0 T) := by
  have hex : ∃ G : E → E, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ EqOn G F D := by
    by_cases hn : D.Nonempty
    · obtain ⟨χ,hχ,hc,hχU,_,h1⟩ := HebbianCutoffPatch.scalar_cutoff hD hn hU hsub
      obtain ⟨hd,hs⟩ := HebbianCutoffPatch.smooth_cutoff_field hU hF hχ hc hχU
      exact ⟨_,hd,hs,fun x hx => by simp only [h1 x hx,one_smul]⟩
    · exact ⟨0,contDiff_const,HasCompactSupport.zero,fun _ hx => (hn ⟨_,hx⟩).elim⟩
  obtain ⟨G,hG,hc,hGF⟩ := hex
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hG (by decide)
  obtain ⟨f,hpath,hcont⟩ := HebbianCutoffFlow.smooth_family hT (0:E) r hG hc
  let φ (x : E) (t : ℝ) := f (x,t)
  have hj : ContinuousOn φ.uncurry (closedBall 0 r ×ˢ Icc 0 T) := hcont
  have hs : staying φ r D T ⊆ closedBall 0 r := fun _ hx => hx.1
  refine ⟨φ,compact_staying hD.isClosed hj,hj.mono (Set.prod_mono hs Subset.rfl),?_,?_⟩
  · intro x hx
    obtain ⟨h0,hd⟩ := hpath x hx.1
    exact ⟨h0,fun t ht => (hd t ht).congr_deriv (hGF (hx.2 t ht))⟩
  · intro g hg0 hstay hg
    obtain ⟨h0,hd⟩ := hpath (g 0) hg0
    have he := unique_cutoff hL (f:=g) (g:=φ (g 0))
      (fun t ht => (hg t ht).congr_deriv (hGF (hstay t ht)).symm) hd h0.symm
    exact ⟨⟨hg0,fun t ht => he ht ▸ hstay t ht⟩,he⟩

end Trapped

variable {k n : ℕ} {τ T ε : ℝ} {A : Mat n n}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem unpack {Y : Mat k k} (h : Y.IsHermitian) : symOf (upper Y) = Y := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf,upper,hij]
  · simpa [symOf,upper,hij] using congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h).eq i) j

theorem packed_deriv (sol : IsSolution τ A W M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (state W M) (field τ A (state W M t)) (Icc 0 T) t := by
  obtain ⟨hpos,hw,hm⟩ := sol t ht.1
  unfold field state
  simp only [unpack hpos.isHermitian]
  apply (hw.mono Icc_subset_Ici_self).prodMk
  apply hasDerivWithinAt_pi.mpr
  intro ij
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hm ij.1.1) ij.1.2).mono Icc_subset_Ici_self

/-- The fixed finite-window floor follows from the true physical damping inequality. -/
theorem official_in_tube (hτ : 0 < τ) (hA : A.PosDef) (hε : 0 < ε)
    (sol : IsSolution τ A W M) {R : ℝ≥0}
    (hsize : ∀ t ∈ Icc 0 T, ‖state W M t‖ ≤ R)
    (hfloor : ∀ v, ε*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    {t : ℝ} (ht : t ∈ Icc 0 T) : state W M t ∈ tube R (Real.exp (-T/τ)*ε) := by
  refine ⟨by simpa only [mem_closedBall,dist_zero_right] using hsize t ht,mem_iInter.mpr fun v => ?_⟩
  change _ ≤ v ⬝ᵥ (symOf (upper (Matrix.of (M t))) *ᵥ v)
  rw [unpack (sol t ht.1).1.isHermitian]
  have h := HebbianGlobalBounds.M_exp_lower_bound hτ hA sol v ht.1
  simp only [star_trivial] at h
  have he : Real.exp (-T/τ) ≤ Real.exp (-t/τ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ht.2) hτ.le)
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  calc Real.exp (-T/τ)*ε*(v ⬝ᵥ v) = Real.exp (-T/τ)*(ε*(v ⬝ᵥ v)) := mul_assoc _ _ _
    _ ≤ Real.exp (-t/τ)*(ε*(v ⬝ᵥ v)) := mul_le_mul_of_nonneg_right he (mul_nonneg hε.le hv)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hfloor v) (Real.exp_pos _).le).trans h

/-- Physical windows with a compact retained initial set, true dynamics, and
exact matching for every bounded official trajectory with the prescribed initial floor. -/
theorem window (hτ : 0 < τ) (hA : A.PosDef) (hT : 0 ≤ T) (hε : 0 < ε) (R : ℝ≥0) :
    let D := tube (k:=k) (n:=n) R (Real.exp (-T/τ)*ε)
    ∃ φ : State k n → ℝ → State k n, IsCompact (staying φ R D T) ∧
      ContinuousOn φ.uncurry (staying φ R D T ×ˢ Icc 0 T) ∧
      (∀ x ∈ staying φ R D T, φ x 0 = x ∧ ∀ t ∈ Icc 0 T, (symOf (φ x t).2).PosDef ∧
        ‖φ x t‖ ≤ R ∧ HasDerivWithinAt (φ x) (field τ A (φ x t)) (Icc 0 T) t) ∧
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → (∀ t ∈ Icc 0 T, ‖state W M t‖ ≤ R) →
          (∀ v, ε*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v)) →
          state W M 0 ∈ staying φ R D T ∧ EqOn (state W M) (φ (state W M 0)) (Icc 0 T) := by
  intro D
  have he : 0 < Real.exp (-T/τ)*ε := mul_pos (Real.exp_pos _) hε
  have hcont : Continuous (fun x : State k n => symOf x.2) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i ≤ j <;> simp only [symOf,Matrix.of_apply,hij,reduceDIte] <;> fun_prop
  have ho : IsOpen {x : State k n | IsUnit (symOf x.2)} := by
    have hset : {x : State k n | IsUnit (symOf x.2)} = {x | (symOf x.2).det ≠ 0} :=
      Set.ext fun x => (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
    rw [hset]
    exact isOpen_ne_fun hcont.matrix_det continuous_const
  obtain ⟨φ,hK,hj,hd,hm⟩ := retained_family hT R (HebbianEndpointTube.compact_tube _ _) ho
    (fun _ hx => (HebbianEndpointTube.positive_on_tube he hx).isUnit)
    (HebbianPhysicalTimeDerivative.smooth_field τ A)
  refine ⟨φ,hK,hj,?_,?_⟩
  · intro x hx
    exact ⟨(hd x hx).1,fun t ht => ⟨HebbianEndpointTube.positive_on_tube he (hx.2 t ht),
      by simpa only [mem_closedBall,dist_zero_right] using (hx.2 t ht).1,(hd x hx).2 t ht⟩⟩
  · intro W M sol hsize hfloor
    exact hm _ (by simpa only [mem_closedBall,dist_zero_right] using hsize 0 ⟨le_rfl,hT⟩)
      (fun _ ht => official_in_tube hτ hA hε sol hsize hfloor ht) (fun _ => packed_deriv sol)

end HebbianPhysicalWindow

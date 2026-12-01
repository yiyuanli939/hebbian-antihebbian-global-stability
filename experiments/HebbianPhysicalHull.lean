import HebbianPhysicalPath
import HebbianTranslationFlow
import HebbianLimitPathODE

/-! The compact translation hull of a single physical forward trajectory.
The real flow used here acts on continuous paths, so the construction does
not require global backward existence from arbitrary physical states. -/

namespace HebbianPhysicalHull

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPath HebbianTranslationFlow HebbianCompactPaths
open scoped Topology NNReal

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem forward_cont (sol : IsSolution τ A W M) :
    ContinuousOn (fun t => (W t, M t)) (Ici (0:ℝ)) :=
  fun _ ht => (derivative_on_tail le_rfl sol ht).continuousWithinAt

/-- The physical trajectory, kept constant before its initial time. -/
noncomputable def forwardPath (sol : IsSolution τ A W M) : C(ℝ, State k n) :=
  extendForward (fun t => (W t, M t)) (forward_cont sol)

/-- An initially uncontrolled compact time interval can be added to the
compact tail without introducing any singular feedback matrix. -/
theorem enlarge_tail (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (hr : ∀ᶠ t in atTop, (W t, M t) ∈ K) :
    ∃ K' : Set (State k n), IsCompact K' ∧ (∀ z ∈ K', (Matrix.of z.2).PosDef) ∧
      ∀ t ≥ 0, (W t, M t) ∈ K' := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 hr
  let q := fun t => (W t, M t)
  let J := Icc (0:ℝ) (max 0 T)
  have co : ContinuousOn q J := (forward_cont sol).mono (fun _ h => h.1)
  refine ⟨K ∪ q '' J, hc.union (isCompact_Icc.image_of_continuousOn co), ?_, ?_⟩
  · intro z hz
    rcases hz with hz | ⟨t,ht,rfl⟩
    · exact hp z hz
    · exact (sol t ht.1).1
  · intro t ht
    by_cases h : t ≤ max 0 T
    · exact Or.inr ⟨t, ⟨ht,h⟩, rfl⟩
    · exact Or.inl (hT t ((le_max_right 0 T).trans (le_of_not_ge h)))

/-- The entire family of time-translates lies in one compact set of
K-valued paths having a common Lipschitz constant. -/
theorem compact_translates (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef) (hr : ∀ t ≥ 0, (W t, M t) ∈ K) :
    ∃ L : ℝ≥0, IsCompact (paths K L) ∧
      ∀ a : ℝ, translation _ a (forwardPath sol) ∈ paths K L := by
  obtain ⟨L,hL⟩ := lipschitz_tail (T:=0) le_rfl sol hc hp hr
  refine ⟨L, compact_paths hc L, fun a => ⟨?_, ?_⟩⟩
  · intro s
    exact hr (max (s+a) 0) (le_max_right _ _)
  · exact lipschitz_translation a (lipschitz_extendForward hL)

/-- The omega-limit in path space is itself nonempty and compact. -/
theorem omega_nonempty_compact (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef) (hr : ∀ t ≥ 0, (W t, M t) ∈ K) :
    (omegaLimit atTop (translation _) {forwardPath sol}).Nonempty ∧
      IsCompact (omegaLimit atTop (translation _) {forwardPath sol}) := by
  obtain ⟨L,hcompact,ht⟩ := compact_translates sol hc hp hr
  have hsub : closure (image2 (translation _) (univ : Set ℝ) {forwardPath sol}) ⊆ paths K L := by
    apply closure_minimal _ hcompact.isClosed
    rintro _ ⟨a,_,x,hx,rfl⟩
    rw [mem_singleton_iff.mp hx]
    exact ht a
  exact ⟨nonempty_omegaLimit_of_isCompact_absorbing _ _ _ hcompact ⟨univ, univ_mem, hsub⟩
      (singleton_nonempty _),
    hcompact.of_isClosed_subset (isClosed_omegaLimit _ _ _)
      ((omegaLimit_subset_closure_image2 _ _ _ univ_mem).trans hsub)⟩

/-- Any complete integral curve in the positive-feedback domain provides
the official half-axis solution with arbitrary real time origin. -/
theorem solution_of_complete {g : C(ℝ,State k n)}
    (hp : ∀ t, (Matrix.of (g t).2).PosDef)
    (hd : ∀ t, HasDerivAt (fun s => g s) (field τ A (g t)) t) (a : ℝ) :
    IsSolution τ A (fun t => (g (t+a)).1) (fun t => (g (t+a)).2) := by
  intro t _
  have h := (hd (t+a)).comp_add_const t a
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := g (t+a))).comp_hasDerivAt t h
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := g (t+a))).comp_hasDerivAt t h
  exact ⟨hp _, h₁.hasDerivWithinAt, h₂.hasDerivWithinAt⟩

/-- Every omega-limit path solves the physical ODE on the whole real axis.
The lower spectral gap need only hold on the chosen compact phase-space set. -/
theorem complete_omega (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef) (hr : ∀ t ≥ 0, (W t, M t) ∈ K)
    {g : C(ℝ,State k n)} (hg : g ∈ omegaLimit atTop (translation _) {forwardPath sol}) :
    (∀ t, g t ∈ K ∧ HasDerivAt (fun s => g s) (field τ A (g t)) t) ∧
      ∀ a : ℝ, IsSolution τ A (fun t => (g (t+a)).1) (fun t => (g (t+a)).2) := by
  have hcluster := (mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).mp hg
  obtain ⟨a,ha,_⟩ := hcluster.exists_seq_tendsto
  have hk (t : ℝ) : g t ∈ K := by
    apply hc.isClosed.mem_of_tendsto (ha.eval (tendsto_const_nhds (x:=t)))
    exact Eventually.of_forall fun i => hr (max (t + a i) 0) (le_max_right _ _)
  have hd := HebbianLimitPathODE.omega_path_hasDerivAt (forward_cont sol) hg
    (fun t ht => derivative_on_tail (T:=0) le_rfl sol ht)
    (fun t => continuousAt_field τ A (hp _ (hk t)))
  exact ⟨fun t => ⟨hk t, hd t⟩, solution_of_complete (fun t => hp _ (hk t)) hd⟩

/-- Evaluation loses no physical cluster state in passing to the path hull. -/
theorem physical_clusters (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef) (hr : ∀ t ≥ 0, (W t, M t) ∈ K) :
    (fun g : C(ℝ,State k n) => g 0) '' omegaLimit atTop (translation _) {forwardPath sol} =
      {z | MapClusterPt z atTop (fun t => (W t, M t))} := by
  obtain ⟨_,hc',htrans⟩ := compact_translates sol hc hp hr
  rw [eval_zero_image_omega (forwardPath sol) hc' (fun a _ => htrans a)]
  have heq : (fun t => forwardPath sol t) =ᶠ[atTop] (fun t => (W t, M t)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact extendForward_of_nonneg _ ht
  ext z
  exact ⟨fun h => h.congrFun heq, fun h => h.congrFun heq.symm⟩

/-- One entry point for a physical trajectory whose tail stays in a compact
regular set. The compact absorbing set is on path space, and every translated
limit path solves the original equation. -/
theorem hull_from_compact_tail (sol : IsSolution τ A W M) {K : Set (State k n)}
    (hc : IsCompact K) (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (hr : ∀ᶠ t in atTop, (W t, M t) ∈ K) :
    ∃ C : Set C(ℝ,State k n), IsCompact C ∧
      (∀ᶠ t in atTop, translation _ t (forwardPath sol) ∈ C) ∧
      (∀ g ∈ omegaLimit atTop (translation _) {forwardPath sol}, ∀ a : ℝ,
        IsSolution τ A (fun t => (g (t+a)).1) (fun t => (g (t+a)).2)) ∧
      (fun g : C(ℝ,State k n) => g 0) '' omegaLimit atTop (translation _) {forwardPath sol} =
        {z | MapClusterPt z atTop (fun t => (W t, M t))} := by
  obtain ⟨K',hc',hp',hr'⟩ := enlarge_tail sol hc hp hr
  obtain ⟨L,hcL,hL⟩ := compact_translates sol hc' hp' hr'
  exact ⟨paths K' L, hcL, Eventually.of_forall hL,
    fun _ hg => (complete_omega sol hc' hp' hr' hg).2, physical_clusters sol hc' hp' hr'⟩

#print axioms hull_from_compact_tail
#print axioms enlarge_tail
#print axioms compact_translates
#print axioms solution_of_complete
#print axioms omega_nonempty_compact
#print axioms complete_omega
#print axioms physical_clusters

end HebbianPhysicalHull

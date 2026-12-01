import Mathlib.Dynamics.OmegaLimit
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Complete translation flow on compact-open path space. The time-zero evaluation
of its positive omega-limit recovers precisely the cluster values of a given
path whenever its forward translates remain in a compact set.
-/

open Set Filter Function
open scoped Topology NNReal

namespace HebbianTranslationFlow

/-- Time translation on continuous paths is a globally defined real flow,
even when the differential equation that generated the path is forward-only. -/
noncomputable def translation (E : Type*) [TopologicalSpace E] : Flow ℝ C(ℝ,E) where
  toFun s f := ⟨fun t => f (t+s), f.continuous.comp (continuous_id.add continuous_const)⟩
  cont' := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.snd.prodMk
      (continuous_snd.add continuous_fst.fst))
  map_add' s u f := by ext t; exact congrArg f (add_assoc t s u).symm
  map_zero' f := by ext t; exact congrArg f (add_zero t)

@[simp] theorem translation_apply {E : Type*} [TopologicalSpace E]
    (s : ℝ) (f : C(ℝ,E)) (t : ℝ) : translation E s f t = f (t+s) := rfl

/-- Positive-time path with its value at zero extended constantly to negative time. -/
noncomputable def extendForward {E : Type*} [TopologicalSpace E] (f : ℝ → E)
    (hf : ContinuousOn f (Ici 0)) : C(ℝ,E) where
  toFun t := f (max t 0)
  continuous_toFun := hf.comp_continuous (continuous_id.max continuous_const)
    fun t => le_max_right t 0

@[simp] theorem extendForward_of_nonneg {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    extendForward f hf t = f t := congrArg f (max_eq_left ht)

@[simp] theorem extendForward_of_nonpos {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : t ≤ 0) :
    extendForward f hf t = f 0 := congrArg f (max_eq_right ht)

theorem lipschitz_extendForward {E : Type*} [PseudoMetricSpace E] {f : ℝ → E}
    {K : ℝ≥0} (hf : LipschitzOnWith K f (Ici 0)) :
    LipschitzWith K (extendForward f hf.continuousOn) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h := hf.dist_le_mul (max x 0) (le_max_right x 0) (max y 0) (le_max_right y 0)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  have hmax := lipschitzWith_max.dist_le_mul (x,(0:ℝ)) (y,(0:ℝ))
  simpa only [NNReal.coe_one, one_mul, dist_prod_same_right] using hmax

theorem lipschitz_translation {E : Type*} [PseudoMetricSpace E]
    (s : ℝ) {f : C(ℝ,E)} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (translation E s f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [translation_apply, Real.dist_eq, add_sub_add_right_eq_sub] using
    hf.dist_le_mul (x+s) (y+s)

/-- Evaluation at zero maps and lifts cluster points. Compactness is needed
only for the reverse inclusion and only for nonnegative translates. -/
theorem eval_zero_image_omega {E : Type*} [TopologicalSpace E] [T2Space E]
    (f : C(ℝ,E)) {K : Set C(ℝ,E)} (hK : IsCompact K)
    (hmem : ∀ t ≥ 0, translation E t f ∈ K) :
    (fun g : C(ℝ,E) => g 0) '' omegaLimit atTop (translation E) {f} =
      {y | MapClusterPt y atTop (f : ℝ → E)} := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hg
    have he : Continuous (fun g : C(ℝ,E) => g 0) := continuous_eval_const _
    simpa [Function.comp_def] using hg.continuousAt_comp he.continuousAt
  · intro hy
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let σ : ℝ → K := fun t => ⟨translation E (max t 0) f, hmem _ (le_max_right _ _)⟩
    let e : K → E := fun p => p.val 0
    have he : Continuous e := (continuous_eval_const _).comp continuous_subtype_val
    have hpath : (f : ℝ → E) =ᶠ[atTop] e ∘ σ := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      simp [e, σ, max_eq_left ht]
    have hcluster : MapClusterPt y (map σ atTop) e := by
      rw [MapClusterPt, map_map]
      exact (show MapClusterPt y atTop (f : ℝ → E) from hy).congrFun hpath
    obtain ⟨g, hgy, hg⟩ := he.isProperMap.clusterPt_of_mapClusterPt hcluster
    refine ⟨g.val, ?_, hgy⟩
    rw [mem_omegaLimit_singleton_iff_mapClusterPt]
    have hg' : MapClusterPt g atTop σ := hg
    apply (hg'.continuousAt_comp continuous_subtype_val.continuousAt).congrFun
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [σ, max_eq_left ht]

/-- Every limiting path is obtained as an actual sequence of translates of the
original forward solution, uniformly on each compact time interval. -/
theorem exists_seq_tendstoUniformlyOn_forward {E : Type*} [UniformSpace E]
    [SecondCountableTopology E] {f : ℝ → E} (hf : ContinuousOn f (Ici 0))
    {g : C(ℝ,E)} (hg : g ∈ omegaLimit atTop (translation E) {extendForward f hf}) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ ∀ J : Set ℝ, IsCompact J →
      TendstoUniformlyOn (fun n t => f (t + u n)) g atTop J := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hg
  obtain ⟨u, hconv, hu⟩ := hg.exists_seq_tendsto
  refine ⟨u, hu, ?_⟩
  intro J hJ
  apply (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hconv J hJ).congr
  obtain ⟨b,hb⟩ := hJ.bddBelow
  filter_upwards [hu.eventually_ge_atTop (-b)] with n hn
  intro t ht
  change extendForward f hf (t+u n) = f (t+u n)
  apply extendForward_of_nonneg
  exact neg_le_iff_add_nonneg'.mp ((neg_le_neg (hb ht)).trans hn)

end HebbianTranslationFlow

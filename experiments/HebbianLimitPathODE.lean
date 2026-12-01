import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic.Linarith
import HebbianTranslationFlow

/-! # Compact-open limits of integral curves and late translates

All-time differentiability of the limit uses only continuity of the field at the
points of the limiting path. The translated paths need only solve the equation
at positive original times. -/

namespace HebbianLimitPathODE

open Set Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter ι} {paths : ι → C(ℝ, E)} {g : C(ℝ, E)} {v : E → E}

omit [NormedSpace ℝ E] in
/-- Composing compact-open limits with a field continuous along the limit curve
gives local uniform convergence of the right-hand sides on an open time set. -/
theorem field_tendstoLocallyUniformlyOn {s : Set ℝ} (hs : IsOpen s)
    (hlim : Tendsto paths l (𝓝 g)) (hv : ∀ t ∈ s, ContinuousAt v (g t)) :
    TendstoLocallyUniformlyOn (fun i t => v (paths i t)) (fun t => v (g t)) l s := by
  apply hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro t ht
  have hg : Tendsto (fun p : ι × ℝ => g p.2) (l ×ˢ 𝓝 t) (𝓝 (g t)) :=
    (g.continuous.tendsto t).comp tendsto_snd
  have hf : Tendsto (fun p : ι × ℝ => paths p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (g t)) :=
    (hlim.comp tendsto_fst).eval tendsto_snd
  exact (((hv t ht).tendsto.comp hg).prodMk_nhds
    ((hv t ht).tendsto.comp hf)).mono_right (nhds_le_uniformity _)

/-- A compact-open limit inherits the ODE on an open set where the approximants
eventually satisfy it. The required eventual index may depend on the set. -/
theorem limit_hasDerivAt [l.NeBot] {s : Set ℝ} (hs : IsOpen s)
    (hlim : Tendsto paths l (𝓝 g)) (hv : ∀ t ∈ s, ContinuousAt v (g t))
    (hode : ∀ᶠ i in l, ∀ t ∈ s, HasDerivAt (fun z => paths i z) (v (paths i t)) t)
    {t : ℝ} (ht : t ∈ s) : HasDerivAt (fun z => g z) (v (g t)) t :=
  hasDerivAt_of_tendstoLocallyUniformlyOn hs (field_tendstoLocallyUniformlyOn hs hlim hv)
    hode (fun _ _ => hlim.eval tendsto_const_nhds) ht

/-- Translate a continuous full-time path by an additive time offset. -/
noncomputable abbrev translate (u : C(ℝ, E)) (a : ℝ) : C(ℝ, E) :=
  HebbianTranslationFlow.translation E a u

/-- Any compact-open limit of translates tending to positive infinity solves the
autonomous ODE for every real time. The path before original time zero is arbitrary. -/
theorem late_translate_hasDerivAt [l.NeBot] {u : C(ℝ, E)} {a : ι → ℝ}
    (ha : Tendsto a l atTop) (hlim : Tendsto (fun i => translate u (a i)) l (𝓝 g))
    (hu : ∀ t, 0 < t → HasDerivAt (fun z => u z) (v (u t)) t)
    (hv : ∀ t, ContinuousAt v (g t)) (t : ℝ) :
    HasDerivAt (fun z => g z) (v (g t)) t := by
  apply limit_hasDerivAt (s := Ioi (t-1)) isOpen_Ioi hlim (fun z _ => hv z) _ (by
    change t-1 < t
    linarith)
  filter_upwards [ha.eventually_gt_atTop (1-t)] with i hi
  intro z hz
  change t-1 < z at hz
  exact (hu (z + a i) (by linarith)).comp_add_const z (a i)

/-- A forward path with arbitrary values before zero has a canonical continuous
extension, agreeing with the original function on the closed ray. -/
noncomputable abbrev freezeBeforeZero (u : ℝ → E) (hu : ContinuousOn u (Ici 0)) : C(ℝ, E) :=
  HebbianTranslationFlow.extendForward u hu

/-- Forward initial-value formulation matching derivatives within the closed ray.
No regularity of the original unextended path at negative times is used. -/
theorem forward_limit_hasDerivAt [l.NeBot] {u : ℝ → E} {a : ι → ℝ}
    (hc : ContinuousOn u (Ici 0)) (ha : Tendsto a l atTop)
    (hlim : Tendsto (fun i => translate (freezeBeforeZero u hc) (a i)) l (𝓝 g))
    (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (v (u t)) (Ici 0) t)
    (hv : ∀ t, ContinuousAt v (g t)) (t : ℝ) :
    HasDerivAt (fun z => g z) (v (g t)) t := by
  apply late_translate_hasDerivAt ha hlim _ hv t
  intro x hx
  change HasDerivAt (fun z => u (max z 0)) (v (u (max x 0))) x
  rw [max_eq_left hx.le]
  apply ((hu x hx.le).hasDerivAt (Ici_mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with z hz using congrArg u (max_eq_left hz)

/-- Every omega-limit path of the project translation flow satisfies the ODE
at all positive and negative real times. An ultrafilter witnessing the cluster
point allows this conclusion without metrizability or a sequential choice. -/
theorem omega_path_hasDerivAt {u : ℝ → E} (hc : ContinuousOn u (Ici 0))
    (hg : g ∈ omegaLimit atTop (HebbianTranslationFlow.translation E)
      {HebbianTranslationFlow.extendForward u hc})
    (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (v (u t)) (Ici 0) t)
    (hv : ∀ t, ContinuousAt v (g t)) (t : ℝ) :
    HasDerivAt (fun z => g z) (v (g t)) t := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hg
  obtain ⟨U, hU, hconv⟩ := mapClusterPt_iff_ultrafilter.mp hg
  exact forward_limit_hasDerivAt (a := id) (l := (U : Filter ℝ))
    hc (tendsto_id.mono_left hU) hconv hu hv t

/-- The complete integral curves in a closed region form a closed subset of the
compact-open path space if the field is continuous at each point of the region. -/
theorem isClosed_integralPaths {K : Set E} (hK : IsClosed K)
    (hv : ∀ x ∈ K, ContinuousAt v x) :
    IsClosed {g : C(ℝ, E) | ∀ t, g t ∈ K ∧ HasDerivAt (fun z => g z) (v (g t)) t} := by
  rw [isClosed_iff_forall_filter]
  intro g l hne hsub hlim
  have hl : Tendsto (fun f : C(ℝ,E) => f) l (𝓝 g) := hlim
  have he : ∀ᶠ f in l, ∀ z, f z ∈ K ∧ HasDerivAt (fun x => f x) (v (f z)) z :=
    le_principal_iff.mp hsub
  have hg (z : ℝ) : g z ∈ K := by
    apply hK.mem_of_tendsto (hl.eval (tendsto_const_nhds (x := z)))
    exact he.mono (fun f hf => (hf z).1)
  intro t
  refine ⟨hg t, limit_hasDerivAt isOpen_univ hl (fun z _ => hv _ (hg z)) ?_ (mem_univ t)⟩
  exact he.mono (fun f hf z _ => (hf z).2)

end HebbianLimitPathODE

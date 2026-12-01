import HebbianEigenvolumePersistence
import HebbianPhysicalPath

namespace HebbianTraceVisit

open Matrix Set Filter HebbianPhysicalPath HebbianEigenvolume HebbianEigenvolumePersistence
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

variable {k n : ℕ} {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- On an interior-precompact trajectory, the determinant recurrence forces
at least one actual cluster point to obey the inverse-trace bound. -/
theorem exists_cluster_trace_le (sol : IsSolution τ A W M) {E : Matrix (Fin n) (Fin k) ℝ}
    (hμ : 0 ≤ μ) (hE : A * E = μ • E) (h0 : vol W E 0 ≠ 0)
    {K : Set (State k n)} (hK : IsCompact K) (hreg : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (hstay : ∀ᶠ t in atTop, (W t,M t) ∈ K) :
    ∃ z : State k n, MapClusterPt z atTop (fun t => (W t,M t)) ∧ μ * (Matrix.of z.2)⁻¹.trace ≤ k := by
  let f (t : ℝ) : State k n := (W t,M t)
  let D := {z | MapClusterPt z atTop f}
  let g (z : State k n) := μ * (Matrix.of z.2)⁻¹.trace
  have hsub : D ⊆ K := fun _ hz => hK.isClosed.mem_of_mapClusterPt hz hstay
  have hd : IsCompact D := hK.of_isClosed_subset isClosed_setOfPred_clusterPt hsub
  obtain ⟨z,_,hz⟩ := hK.exists_mapClusterPt_of_frequently hstay.frequently
  have hg (y : State k n) (hy : y ∈ D) : ContinuousAt g y := by
    have hm := hreg y (hsub hy)
    have hi : ContinuousAt (fun N : Matrix (Fin k) (Fin k) ℝ => N⁻¹) (Matrix.of y.2) :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hm.det_pos.ne')
    have hc : Continuous (fun X : Matrix (Fin k) (Fin k) ℝ => μ * X.trace) := by fun_prop
    have hs : ContinuousAt (fun z : State k n => Matrix.of z.2) y := continuous_snd.continuousAt
    exact hc.continuousAt.comp (hi.comp (f := fun z : State k n => Matrix.of z.2) hs)
  obtain ⟨p,hp,hmin⟩ := hd.exists_isMinOn ⟨z,hz⟩ (fun y hy => (hg y hy).continuousWithinAt)
  refine ⟨p,hp,?_⟩
  change g p ≤ k
  by_contra! hbad
  let ε := (g p-k)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have he' : k+ε < g p := by dsimp [ε]; linarith
  have hnb : {z | (k:ℝ)+ε < g z} ∈ 𝓝ˢ D := mem_nhdsSet_iff_forall.mpr fun y hy =>
    (hg y hy).tendsto.eventually_const_lt (he'.trans_le (hmin hy))
  have hnear := hK.tendsto_nhdsSet_of_mapClusterPt (s' := D) hstay (fun _ _ h => h)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hstay.and (hnear.eventually hnb))
  let s := max T 0
  have hs : 0 ≤ s := le_max_right _ _
  let obs (y : State k n) := (Matrix.of y.1 * E).det ^ 2
  have hobs : Continuous obs := by dsimp [obs]; fun_prop
  obtain ⟨C,hC⟩ := hK.bddAbove_image hobs.continuousOn
  let Ws (u : ℝ) := W (s+u)
  let Ms (u : ℝ) := M (s+u)
  have hvol : vol Ws E 0 ≠ 0 := by simpa [Ws,vol] using vol_ne_zero sol hμ hE h0 hs
  have hcap (u : ℝ) (hu : 0 ≤ u) : vol Ws E u ^ 2 ≤ C :=
    hC ⟨f (s+u),(hT _ ((le_max_left T 0).trans (le_add_of_nonneg_right hu))).1,rfl⟩
  have hsSol : IsSolution τ A Ws Ms := shifted_solution sol hs
  obtain ⟨u,hu,h⟩ := recurrent_inverse_trace hsSol hμ hE hvol hcap he (le_refl 0)
  exact (not_lt_of_ge h) (hT _ ((le_max_left T 0).trans (le_add_of_nonneg_right hu))).2

end HebbianTraceVisit

import HebbianInteriorConclusion

namespace HebbianAsymptoticRest

open Filter Set Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPath HebbianInteriorConclusion
open scoped Topology

/-- A continuous observable that takes the same value at every cluster point on
a compact tail converges to that value. Only local limits at those points are required. -/
theorem observable_tendsto {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter I} {f : I → X} {g : X → Y} {K : Set X} {b : Y} (hK : IsCompact K)
    (ht : ∀ᶠ t in l, f t ∈ K)
    (h : ∀ x ∈ K, MapClusterPt x l f → Tendsto g (𝓝 x) (𝓝 b)) :
    Tendsto (fun t => g (f t)) l (𝓝 b) := by
  let C := {x : X | x ∈ K ∧ MapClusterPt x l f}
  have hf : Tendsto f l (𝓝ˢ C) := hK.tendsto_nhdsSet_of_mapClusterPt ht (fun _ hx hz => ⟨hx,hz⟩)
  have hg : Tendsto g (𝓝ˢ C) (𝓝 b) := by
    rw [tendsto_iff_comap, nhdsSet_le]
    exact fun x hx => tendsto_iff_comap.mp (h x hx.1 hx.2)
  exact hg.comp hf

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

/-- The physical vector field tends to zero along the whole precompact interior tail. -/
theorem field_tendsto_zero (hk : 0 < k) (hn : 0 < n) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) {K : Set (State k n)} (hK : IsCompact K)
    (hreg : ∀ z ∈ K, (Matrix.of z.2).PosDef) (ht : ∀ᶠ t in atTop, (W t,M t) ∈ K) :
    Tendsto (fun t => field τ A (W t,M t)) atTop (𝓝 0) := by
  apply observable_tendsto hK ht
  intro z _ hz
  obtain ⟨hp,hw,hm⟩ := cluster_equilibrium hk hn hτ hhalf hA sol hK hreg ht hz
  have hz0 : field τ A z = 0 := by
    simp only [field, hw, hm]
    rfl
  exact hz0 ▸ (continuousAt_field τ A hp)

/-- Both ordinary derivatives converge to zero, in the original raw coordinates. -/
theorem derivatives_tendsto_zero (hk : 0 < k) (hn : 0 < n) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) {K : Set (State k n)} (hK : IsCompact K)
    (hreg : ∀ z ∈ K, (Matrix.of z.2).PosDef) (ht : ∀ᶠ t in atTop, (W t,M t) ∈ K) :
    Tendsto (deriv W) atTop (𝓝 0) ∧ Tendsto (deriv M) atTop (𝓝 0) := by
  have hf := field_tendsto_zero hk hn hτ hhalf hA sol hK hreg ht
  have he : (fun t => field τ A (W t,M t)) =ᶠ[atTop] (fun t => (deriv W t,deriv M t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact Prod.ext (((sol t ht.le).2.1.hasDerivAt (Ici_mem_nhds ht)).deriv.symm)
      (((sol t ht.le).2.2.hasDerivAt (Ici_mem_nhds ht)).deriv.symm)
  exact ⟨(hf.congr' he).fst_nhds,(hf.congr' he).snd_nhds⟩

end HebbianAsymptoticRest

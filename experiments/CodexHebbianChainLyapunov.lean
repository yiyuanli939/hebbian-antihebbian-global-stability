import Mathlib

/-!
Finite stationary values force a Lyapunov function to be constant on a compact
internally chain-transitive set. Use the subtype of that set for X. The proof
works on X even if the frozen output blocks differ between its orbits.
-/

namespace HebbianChainLyapunov

open Set Relation

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- The part of internal chain transitivity using orbit segments of length ≥ 1.
The endpoint x of one segment and the start y of the next may differ by ε. -/
def HasUnitChains (φ : ℝ → X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ x y : X,
    ReflTransGen (fun p q : X => ∃ t : ℝ, 1 ≤ t ∧ dist (φ t p) q < ε) x y

private theorem cannot_rise {φ : ℝ → X → X} {V : X → ℝ} {levels : Set ℝ}
    (hφ : Continuous (φ 1)) (hV : Continuous V) (hfin : levels.Finite)
    (hdec : ∀ x, V (φ 1 x) ≤ V x)
    (hlater : ∀ x t, 1 ≤ t → V (φ t x) ≤ V (φ 1 x))
    (hcrit : ∀ x, V (φ 1 x) = V x → V x ∈ levels)
    (hchain : HasUnitChains φ) (x y : X) : ¬ V x < V y := by
  intro hxy
  obtain ⟨a, ⟨hxa, hay⟩, ha⟩ := (Ioo_infinite hxy).exists_notMem_finite hfin
  let K : Set X := {p | V p ≤ a}
  have hK : IsCompact K := (isClosed_le hV continuous_const).isCompact
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn (show K.Nonempty from ⟨x, hxa.le⟩)
    ((hV.comp hφ).continuousOn)
  have hzle : V z ≤ a := hz
  have hstrict : V (φ 1 z) < a := by
    refine lt_of_le_of_ne ((hdec z).trans hzle) ?_
    intro he
    have hza : V z = a := le_antisymm hzle (he ▸ hdec z)
    exact ha (hza ▸ hcrit z (he.trans hza.symm))
  obtain ⟨ε, hε, hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hV) (a - V (φ 1 z)) (sub_pos.mpr hstrict)
  have hstep {p q : X} (hp : p ∈ K)
      (hpq : ∃ t : ℝ, 1 ≤ t ∧ dist (φ t p) q < ε) : q ∈ K := by
    obtain ⟨t, ht, hdist⟩ := hpq
    have jump := hunif hdist
    rw [Real.dist_eq] at jump
    have hbelow : V (φ 1 p) ≤ V (φ 1 z) := isMaxOn_iff.mp hmax p hp
    have hbound := hlater p t ht
    change V q ≤ a
    linarith [(abs_lt.mp jump).1]
  have hpres {p q : X}
      (hreach : ReflTransGen (fun u v : X => ∃ t : ℝ, 1 ≤ t ∧ dist (φ t u) v < ε) p q)
      (hp : p ∈ K) : q ∈ K := by
    induction hreach with
    | refl => exact hp
    | tail _ hlast ih => exact hstep ih hlast
  have hyK : y ∈ K := hpres (hchain ε hε x y) hxa.le
  exact (not_le_of_gt hay) hyK

/-- Finite critical values suffice; no transitivity is assumed within the fibers
of a previously frozen output block. -/
theorem constant_of_finite_stationary_values
    {φ : ℝ → X → X} {V : X → ℝ} {levels : Set ℝ}
    (hφ : Continuous (φ 1)) (hV : Continuous V) (hfin : levels.Finite)
    (hdec : ∀ x, V (φ 1 x) ≤ V x)
    (hlater : ∀ x t, 1 ≤ t → V (φ t x) ≤ V (φ 1 x))
    (hcrit : ∀ x, V (φ 1 x) = V x → V x ∈ levels)
    (hchain : HasUnitChains φ) (x y : X) : V x = V y := by
  exact le_antisymm
    (le_of_not_gt (cannot_rise hφ hV hfin hdec hlater hcrit hchain y x))
    (le_of_not_gt (cannot_rise hφ hV hfin hdec hlater hcrit hchain x y))

end HebbianChainLyapunov

namespace HebbianChainLyapunov

open Set
variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- If the potential does not lose energy in one unit of time, its right
derivative at the initial time vanishes. -/
theorem stationary_of_equal_endpoints {v : ℝ → ℝ} {g : ℝ}
    (hm : AntitoneOn v (Ici 0)) (he : v 1 = v 0)
    (hd : HasDerivWithinAt v g (Ici 0) 0) : g = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hc : HasDerivWithinAt v 0 (Icc 0 1) 0 := by
    apply (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (v 0)).congr_of_mem _ h0
    intro t ht
    refine le_antisymm (hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr ht.1) ht.1) ?_
    rw [← he]
    exact hm (mem_Ici.mpr ht.1) (mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) ht.2
  have hu := uniqueDiffOn_Icc_zero_one 0 h0
  exact ((hd.mono Icc_subset_Ici_self).derivWithin hu).symm.trans (hc.derivWithin hu)

/-- Differential version used at each input eigenvalue in spectral peeling. -/
theorem constant_of_finite_zero_derivative_values
    {φ : ℝ → X → X} {V g : X → ℝ} {levels : Set ℝ}
    (hzero : ∀ x, φ 0 x = x) (hφ : Continuous (φ 1))
    (hV : Continuous V) (hfin : levels.Finite)
    (hm : ∀ x, AntitoneOn (fun t => V (φ t x)) (Ici 0))
    (hd : ∀ x, HasDerivWithinAt (fun t => V (φ t x)) (g x) (Ici 0) 0)
    (hcrit : ∀ x, g x = 0 → V x ∈ levels)
    (hchain : HasUnitChains φ) (x y : X) : V x = V y := by
  apply constant_of_finite_stationary_values hφ hV hfin _ _ _ hchain
  · intro z
    simpa only [hzero] using hm z (mem_Ici.mpr (le_refl (0:ℝ)))
      (mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) zero_le_one
  · intro z t ht
    exact hm z (mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) (mem_Ici.mpr (zero_le_one.trans ht)) ht
  · intro z heq
    apply hcrit z
    apply stationary_of_equal_endpoints (hm z) _ (hd z)
    simpa only [hzero] using heq

end HebbianChainLyapunov

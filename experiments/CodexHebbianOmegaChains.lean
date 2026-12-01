import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Internal orbit chains on a precompact omega-limit

For a continuous real flow, the omega-limit of a point with a compact
absorbing set admits internal chains joining every pair of its points.
All segments have lengths in [1,2].  The conclusion can be used directly
with the unit-chain Lyapunov lemma by taking the subtype of the omega-limit.
-/

namespace HebbianOmegaChains

open Set Filter Relation
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- All accumulation points belong to any compact absorbing set. -/
theorem omega_subset_absorber (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) :
    omegaLimit atTop φ ({x₀} : Set X) ⊆ C := by
  have hmaps : ∀ᶠ t in atTop, MapsTo (φ t) {x₀} C := by
    filter_upwards [htail] with t ht
    simpa [MapsTo] using ht
  refine (omegaLimit_subset_closure_image2 atTop φ ({x₀} : Set X) hmaps).trans ?_
  exact closure_minimal (image2_subset_iff.mpr fun _t ht => ht) hc.isClosed

/-- Compactness needed for the Lyapunov lemma on the limit-set subtype. -/
theorem compact_limit (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) :
    IsCompact (omegaLimit atTop φ ({x₀} : Set X)) :=
  hc.of_isClosed_subset (isClosed_omegaLimit _ _ _) (omega_subset_absorber φ x₀ hc htail)

/-- Orbit segments with endpoints perturbed inside the limit set. -/
theorem omega_internal_chains (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C)
    {ε : ℝ} (hε : 0 < ε)
    (x y : omegaLimit atTop φ ({x₀} : Set X)) :
    ReflTransGen (fun p q : omegaLimit atTop φ ({x₀} : Set X) =>
      ∃ t ∈ Icc (1 : ℝ) 2, dist (φ t p.val) q.val < ε) x y := by
  let K := omegaLimit atTop φ ({x₀} : Set X)
  have hmaps : ∀ᶠ t in atTop, MapsTo (φ t) {x₀} C := by
    filter_upwards [htail] with t ht
    simpa [MapsTo] using ht
  have hKC : K ⊆ C := omega_subset_absorber φ x₀ hc htail
  obtain ⟨δ, hδ, hun⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hc).uniformContinuousOn_of_continuous
      (φ.cont'.continuousOn : ContinuousOn (Function.uncurry φ.toFun) (Icc (1:ℝ) 2 ×ˢ C)))
    (ε/2) (half_pos hε)
  let d := min δ (ε/2)
  have hd : 0 < d := lt_min hδ (half_pos hε)
  have hUniform {v : ℝ} (hv : v ∈ Icc (1:ℝ) 2) {p q : X} (hp : p ∈ C) (hq : q ∈ C)
      (h : dist p q < d) : dist (φ v p) (φ v q) < ε/2 := by
    apply hun _ (show (v,p) ∈ Icc (1:ℝ) 2 ×ˢ C from ⟨hv,hp⟩)
      _ (show (v,q) ∈ Icc (1:ℝ) 2 ×ˢ C from ⟨hv,hq⟩)
    simpa [Prod.dist_eq] using h.trans_le (min_le_left δ (ε/2))
  let U := ⋃ p : K, Metric.ball p.val d
  have ho : IsOpen U := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hKu : K ⊆ U := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩, Metric.mem_ball_self hd⟩
  have hn := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop φ ({x₀} : Set X) hc hmaps ho hKu
  obtain ⟨T, hT⟩ := eventually_atTop.1 (htail.and hn)
  have hvis (p : K) (b : ℝ) : ∃ t ≥ b, dist (φ t x₀) p.val < d := by
    have hcl := (mem_omegaLimit_singleton_iff_mapClusterPt atTop φ x₀ p.val).1 p.property
    exact frequently_atTop.1 (mapClusterPt_iff_frequently.mp hcl (Metric.ball p.val d)
      (Metric.ball_mem_nhds _ hd)) b
  obtain ⟨s, hs, hxs⟩ := hvis x T
  obtain ⟨t, ht, hyt⟩ := hvis y (s+1)
  let R (p q : K) := ∃ v ∈ Icc (1:ℝ) 2, dist (φ v p.val) q.val < ε
  have hreach (j : ℕ) : ∃ p : K, ReflTransGen R x p ∧ dist p.val (φ (s+j) x₀) < d := by
    induction j with
    | zero => exact ⟨x,.refl, by simpa [dist_comm] using hxs⟩
    | succ j ih =>
      obtain ⟨p, hp, hclose⟩ := ih
      have hj : T ≤ s+(j:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hj' : T ≤ s+((j+1:ℕ):ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (j+1)]
      have hn' : φ (s+((j+1:ℕ):ℝ)) x₀ ∈ U := (hT _ hj').2 (mem_singleton _)
      obtain ⟨q,hq⟩ := mem_iUnion.mp hn'
      change dist (φ _ x₀) q.val < d at hq
      have he := hUniform (v := 1) (by constructor <;> norm_num) (hKC p.property)
        (hT _ hj).1 hclose
      rw [← φ.map_add] at he
      have heq : 1+(s+(j:ℝ))=s+((j+1:ℕ):ℝ) := by push_cast; ring
      rw [heq] at he
      exact ⟨q,hp.tail ⟨1, by constructor <;> norm_num,
        (dist_triangle _ _ _).trans_lt (by linarith [hq.trans_le (min_le_right δ (ε/2))])⟩,
        by rwa [dist_comm]⟩
  let N := ⌊t-s-1⌋₊
  have hN : (N:ℝ) ≤ t-s-1 := Nat.floor_le (by linarith)
  have hN' : t-s-1 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  let v := t-(s+N)
  have hv : v ∈ Icc (1:ℝ) 2 := by dsimp [v]; constructor <;> linarith
  obtain ⟨p,hp,hpclose⟩ := hreach N
  have hTN : T ≤ s+(N:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have he := hUniform hv (hKC p.property) (hT _ hTN).1 hpclose
  rw [← φ.map_add, show v+(s+(N:ℝ))=t by dsimp [v]; ring] at he
  exact hp.tail ⟨v,hv,(dist_triangle _ _ _).trans_lt
    (by linarith [hyt.trans_le (min_le_right δ (ε/2))])⟩

/-- The restricted real flow on the omega-limit of a single point. -/
def limitFlow (φ : Flow ℝ X) (x₀ : X) :
    Flow ℝ (omegaLimit atTop φ ({x₀} : Set X)) :=
  φ.restrict (Flow.isInvariant_omegaLimit atTop φ {x₀} (fun t =>
    tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b-t, fun a ha => by
      change b ≤ t+a
      linarith⟩)))

/-- In the precise relation used by the Lyapunov induction, retaining only
the lower bound on the segment duration. -/
theorem omega_hasUnitChains (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) :
    ∀ ε : ℝ, 0 < ε → ∀ x y : omegaLimit atTop φ ({x₀} : Set X),
      ReflTransGen (fun p q => ∃ t : ℝ, 1 ≤ t ∧ dist (limitFlow φ x₀ t p) q < ε) x y := by
  intro ε hε x y
  apply ReflTransGen.mono _ x y (omega_internal_chains φ x₀ hc htail hε x y)
  rintro p q ⟨t,ht,hd⟩
  exact ⟨t, ht.1, hd⟩

end HebbianOmegaChains

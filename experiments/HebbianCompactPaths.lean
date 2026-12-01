import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-! Compact path sets for the real translation flow.
The target compact set stays inside the regular part of the physical phase space.
A single Lipschitz constant on a forward tail suffices. -/

namespace HebbianCompactPaths

open Set
open scoped NNReal

variable {E : Type*} [MetricSpace E]

/-- Paths of bounded speed which take all their values in the indicated set. -/
def paths (K : Set E) (L : ℝ≥0) : Set C(ℝ, E) :=
  {f | (∀ t, f t ∈ K) ∧ LipschitzWith L f}

/-- Compactness in the compact-open topology, without assuming that the
real time axis or the whole physical state space is compact. -/
theorem compact_paths {K : Set E} (hK : IsCompact K) (L : ℝ≥0) :
    IsCompact (paths K L) := by
  let S := paths K L
  have him : ContinuousMap.toFun '' S =
      (Set.univ.pi (fun _ : ℝ => K)) ∩ {f : ℝ → E | LipschitzWith L f} := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨fun t _ => hg.1 t, hg.2⟩
    · rintro ⟨hr, hl⟩
      exact ⟨⟨f, hl.continuous⟩, ⟨fun t => hr t (mem_univ _), hl⟩, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [him]
    exact (isCompact_univ_pi fun _ : ℝ => hK).inter_right
      (isClosed_setOfPred_lipschitzWith L)
  · exact (LipschitzWith.uniformEquicontinuous (fun f : S => (f.val : ℝ → E)) L
      (fun f => f.property.2)).equicontinuous

section Forward

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous vector field is bounded on a compact part of its domain.
The mean-value theorem gives a single Lipschitz bound for a whole forward tail. -/
theorem forward_lipschitz {K : Set Y} (hK : IsCompact K) {v : Y → Y}
    (hv : ContinuousOn v K) {z : ℝ → Y} {T : ℝ}
    (hz : ∀ t ∈ Ici T, z t ∈ K)
    (hd : ∀ t ∈ Ici T, HasDerivWithinAt z (v (z t)) (Ici T) t) :
    ∃ L : ℝ≥0, LipschitzOnWith L z (Ici T) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hv.norm
  refine ⟨C.toNNReal, (convex_Ici T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd ?_⟩
  intro t ht
  exact_mod_cast (hC ⟨z t, hz t ht, rfl⟩).trans (Real.le_coe_toNNReal C)

end Forward

end HebbianCompactPaths

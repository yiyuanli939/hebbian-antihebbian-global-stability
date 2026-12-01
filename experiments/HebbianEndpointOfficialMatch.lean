import HebbianEndpointScaledPath
import HebbianEndpointCutoffInvariants
import Mathlib.Analysis.ODE.Gronwall

/-! Forward uniqueness for the finite endpoint windows in official physical coordinates. -/
namespace HebbianEndpointOfficialMatch

open Matrix Set Filter
open scoped Topology
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf IsSolution)
open HebbianEndpointSecant (Mat scaledField secant)
open HebbianPhysicalPullback (State)
open HebbianEndpointScaledPath (path)

variable {k n : ℕ} {A : Mat n n}

/-- The secant is bounded on the compact image of a pair of invertible trajectories.
The resulting linear comparison equation with zero initial difference vanishes everywhere. -/
theorem finite_unique {a b : ℝ} {v w : ℝ → State k n}
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (scaledField A (v t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (scaledField A (w t)) (Icc a b) t)
    (hpv : ∀ t ∈ Icc a b, IsUnit (symOf (v t).2))
    (hpw : ∀ t ∈ Icc a b, IsUnit (symOf (w t).2)) (hi : v a = w a) : EqOn v w (Icc a b) := by
  let B t := secant A (w t) (v t)
  have hc : ContinuousOn B (Icc a b) := by
    intro t ht
    exact (HebbianEndpointSecant.continuousAt_secant A (hpw t ht) (hpv t ht)).comp_continuousWithinAt
      (f:=fun u => (w u,v u)) ((hw t ht).continuousWithinAt.prodMk (hv t ht).continuousWithinAt)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let f t := v t - w t
  have hd (t) (ht : t ∈ Icc a b) : HasDerivWithinAt f (B t (f t)) (Icc a b) t := by
    apply ((hv t ht).sub (hw t ht)).congr_deriv
    exact HebbianEndpointSecant.field_difference A (hpw t ht) (hpv t ht)
  have hf := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K:=C) (f:=f)
    (f':=fun t => B t (f t)) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with u hu hut
      exact ⟨ht.1.trans hu,hut.le⟩)) (by simp only [f,hi,sub_self])
    (fun t ht => ((B t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC t (Ico_subset_Icc_self ht)) (norm_nonneg _)))
  exact fun t ht => sub_eq_zero.mp (hf t ht)

variable {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
  {s : ℝ} {z : ℝ → State k n}

/-- Any official solution agrees on a whole closed window with every finite-window
trajectory sharing its initial state. -/
theorem match_on (hA : A.PosSemidef) (sol : IsSolution (1/2) A W M)
    (hz : ∀ t ∈ Icc 1 s, HasDerivWithinAt z (scaledField A (z t)) (Icc 1 s) t)
    (hi : path W M 1 = z 1) : EqOn (path W M) z (Icc 1 s) := by
  have hp := HebbianEndpointScaledPath.feedback_posDef sol (s:=1) le_rfl
  rw [hi] at hp
  apply finite_unique (A:=A) _ hz _ _ hi
  · exact fun t ht => (HebbianEndpointScaledPath.hasDerivWithinAt_path sol ht.1).mono Icc_subset_Ici_self
  · exact fun t ht => (HebbianEndpointScaledPath.feedback_posDef sol ht.1).isUnit
  · intro t ht
    exact (HebbianEndpointCutoffInvariants.packed_invariants (χ:=fun _ => 1) hA hp
      (fun _ _ => zero_le_one) (fun u hu => by simpa only [one_smul] using hz u hu) ht).2.1.isUnit

theorem match_at_terminal (hA : A.PosSemidef) (sol : IsSolution (1/2) A W M)
    (hz : ∀ t ∈ Icc 1 s, HasDerivWithinAt z (scaledField A (z t)) (Icc 1 s) t)
    (hi : path W M 1 = z 1) (hs : 1 ≤ s) : path W M s = z s :=
  match_on hA sol hz hi ⟨hs,le_rfl⟩

end HebbianEndpointOfficialMatch

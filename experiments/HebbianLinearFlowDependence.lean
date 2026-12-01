import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Uniform dependence of linear solutions on the coefficient path

On a finite interval two paths with the same initial condition differ by at
most their uniform coefficient error times an explicit Grönwall factor.
No topology or countability assumption is imposed on the parameter filter. -/

namespace HebbianLinearFlowDependence

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero-initial-data Grönwall bound is linear in the forcing size. -/
theorem gronwall_forcing (K ε t : ℝ) :
    gronwallBound 0 K ε t = ε * gronwallBound 0 K 1 t := by
  by_cases h : K = 0
  · simp [h, gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 h, zero_mul, zero_add]
    ring

/-- The differential error consists of the perturbed operator acting on the
state error and the operator error acting on the unperturbed state. -/
theorem path_error {a b K M δ : ℝ} {u v : ℝ → E} {A B : ℝ → E →L[ℝ] E}
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (B t (v t)) (Icc a b) t)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t)
    (hi : v a = u a) (hK : ∀ t ∈ Ico a b, ‖B t‖ ≤ K)
    (hM : ∀ t ∈ Ico a b, ‖u t‖ ≤ M)
    (hδ : ∀ t ∈ Ico a b, ‖B t - A t‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖v t - u t‖ ≤ gronwallBound 0 K (δ * M) (t-a) := by
  let d := fun s => v s - u s
  have hd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt d
      (B s (v s) - A s (u s)) (Icc a b) s := (hv s hs).sub (hu s hs)
  apply norm_le_gronwallBound_of_norm_deriv_right_le (f := d)
    (f' := fun s => B s (v s) - A s (u s))
    (fun s hs => (hd s hs).continuousWithinAt) _ (by simp [d, hi]) _ t ht
  · intro s hs
    apply (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)] with x hx hxb
    exact ⟨hs.1.trans hx, hxb.le⟩
  · intro s hs
    have hsplit : B s (v s) - A s (u s) = B s (d s) + (B s - A s) (u s) := by
      simp only [d, map_sub, sub_apply]
      abel
    rw [hsplit]
    apply (norm_add_le _ _).trans (add_le_add _ _)
    · exact ((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK s hs) (norm_nonneg _))
    · exact ((B s - A s).le_opNorm _).trans
        (mul_le_mul (hδ s hs) (hM s hs) (norm_nonneg _) ((norm_nonneg _).trans (hδ s hs)))

/-- Uniform convergence of coefficients gives uniform convergence of the
solutions on the full closed interval. Only eventual data for the varying
solutions are needed. -/
theorem solutions_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {a b K M : ℝ} {u : ℝ → E} {v : ι → ℝ → E}
    {A : ℝ → E →L[ℝ] E} {B : ι → ℝ → E →L[ℝ] E}
    (hK₀ : 0 ≤ K) (hM₀ : 0 ≤ M)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t)
    (hv : ∀ᶠ y in l, ∀ t ∈ Icc a b, HasDerivWithinAt (v y)
      (B y t (v y t)) (Icc a b) t)
    (hi : ∀ᶠ y in l, v y a = u a)
    (hK : ∀ᶠ y in l, ∀ t ∈ Ico a b, ‖B y t‖ ≤ K)
    (hM : ∀ t ∈ Ico a b, ‖u t‖ ≤ M)
    (hB : TendstoUniformlyOn B A l (Ico a b)) :
    TendstoUniformlyOn v u l (Icc a b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let C := max (M * gronwallBound 0 K 1 (b-a)) 0 + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε hC
  filter_upwards [hv, hi, hK, Metric.tendstoUniformlyOn_iff.mp hB δ hδ] with y hy hyi hyK hyB
  intro t ht
  rw [dist_comm, dist_eq_norm]
  have h := path_error hy hu hyi hyK hM (δ := δ) (fun s hs =>
    by simpa only [← dist_eq_norm, dist_comm (B y s)] using (hyB s hs).le) ht
  calc
    ‖v y t - u t‖ ≤ gronwallBound 0 K (δ * M) (t-a) := h
    _ ≤ gronwallBound 0 K (δ * M) (b-a) :=
      gronwallBound_mono le_rfl (mul_nonneg hδ.le hM₀) hK₀ (sub_le_sub_right ht.2 a)
    _ = δ * (M * gronwallBound 0 K 1 (b-a)) := by rw [gronwall_forcing K (δ*M), mul_assoc]
    _ < δ * C := mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one)) hδ
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- Left composition is a contraction in its operator coefficient. -/
private theorem norm_left_comp_le (B : E →L[ℝ] E) :
    ‖ContinuousLinearMap.compL ℝ E E E B‖ ≤ ‖B‖ :=
  (ContinuousLinearMap.compL ℝ E E E B).opNorm_le_bound (norm_nonneg _) fun J =>
    B.opNorm_comp_le J

/-- The fundamental-operator equation J' = B ∘ J depends continuously on B
in operator norm, uniformly over finite time. -/
theorem fundamental_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {a b K M : ℝ} {J : ℝ → E →L[ℝ] E} {V : ι → ℝ → E →L[ℝ] E}
    {A : ℝ → E →L[ℝ] E} {B : ι → ℝ → E →L[ℝ] E}
    (hK₀ : 0 ≤ K) (hM₀ : 0 ≤ M)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((A t).comp (J t)) (Icc a b) t)
    (hV : ∀ᶠ y in l, ∀ t ∈ Icc a b, HasDerivWithinAt (V y)
      ((B y t).comp (V y t)) (Icc a b) t)
    (hi : ∀ᶠ y in l, V y a = J a)
    (hK : ∀ᶠ y in l, ∀ t ∈ Ico a b, ‖B y t‖ ≤ K)
    (hM : ∀ t ∈ Ico a b, ‖J t‖ ≤ M)
    (hB : TendstoUniformlyOn B A l (Ico a b)) :
    TendstoUniformlyOn V J l (Icc a b) := by
  let L := ContinuousLinearMap.compL ℝ E E E
  refine solutions_tendstoUniformlyOn (A := fun t => L (A t)) (B := fun y t => L (B y t))
    hK₀ hM₀ hJ hV hi ?_ hM ?_
  · filter_upwards [hK] with y hy
    exact fun t ht => (norm_left_comp_le _).trans (hy t ht)
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hB ε hε] with y hy t ht
    rw [dist_eq_norm, ← map_sub L]
    exact lt_of_le_of_lt (norm_left_comp_le _) (by simpa only [dist_eq_norm] using hy t ht)

/-- For a continuous reference coefficient the compact interval supplies both
bounds automatically, including the eventual bound on perturbed coefficients.
The initial operator can be the identity or any common initial value. -/
theorem fundamental_endpoint {ι : Type*} {l : Filter ι} {a b : ℝ} (hab : a ≤ b)
    {J : ℝ → E →L[ℝ] E} {V : ι → ℝ → E →L[ℝ] E}
    {A : ℝ → E →L[ℝ] E} {B : ι → ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Icc a b))
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((A t).comp (J t)) (Icc a b) t)
    (hV : ∀ᶠ y in l, ∀ t ∈ Icc a b, HasDerivWithinAt (V y)
      ((B y t).comp (V y t)) (Icc a b) t)
    (hi : ∀ᶠ y in l, V y a = J a)
    (hB : TendstoUniformlyOn B A l (Ico a b)) :
    Tendsto (fun y => V y b) l (𝓝 (J b)) := by
  obtain ⟨KA, hKA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hc : ContinuousOn J (Icc a b) := fun t ht => (hJ t ht).continuousWithinAt
  obtain ⟨MJ, hMJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply (fundamental_tendstoUniformlyOn (K := max (KA+1) 0) (M := max MJ 0)
    (le_max_right _ _) (le_max_right _ _) hJ hV hi _
    (fun t ht => (hMJ t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)) hB).tendsto_at
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hB 1 zero_lt_one] with y hy t ht
  have hd : ‖B y t - A t‖ ≤ 1 := by
    simpa only [← dist_eq_norm, dist_comm (B y t)] using (hy t ht).le
  exact (norm_le_norm_add_norm_sub' (B y t) (A t)).trans
    ((add_le_add (hKA t (Ico_subset_Icc_self ht)) hd).trans (le_max_left _ _))

end HebbianLinearFlowDependence

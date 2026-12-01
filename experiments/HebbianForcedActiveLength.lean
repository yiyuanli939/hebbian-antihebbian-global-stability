import HebbianEnergyLength
import HebbianFiniteEnergyLevels
import HebbianPhysicalEnergyGap

/-! # Finite length with integrable, possibly unbounded frame error

R is the tail integral of the error norm. In particular R' = -ε.
Only the tail primitive has an exponential upper bound; no pointwise
decay or uniform bound on ε is imposed. -/

namespace HebbianForcedActiveLength

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Correcting the limiting energy gap by the primitive of the forcing makes
it nonnegative and monotone. Its regularized square root controls the whole
perturbed path, both its point limit and its length on all finite partitions. -/
theorem forced_length {z v : ℝ → E} {V dV R ε d : ℝ → ℝ}
    {h T c C K B : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hz : ∀ t ≥ T, HasDerivAt z (v t) t)
    (hV : ∀ t ≥ T, HasDerivAt V (dV t) t)
    (hR : ∀ t ≥ T, HasDerivAt R (-ε t) t)
    (hRlim : Tendsto R atTop (𝓝 0)) (hVlim : Tendsto V atTop (𝓝 h))
    (herr : ∀ t ≥ T, R t ≤ B * Real.exp (-t))
    (hvel : ∀ t ≥ T, ‖v t‖ ≤ d t + ε t)
    (hdiss : ∀ t ≥ T, c * d t ^ 2 - C * ε t ≤ dV t)
    (hgap : ∀ t ≥ T, |V t - h| ≤ K * d t ^ 2) :
    ∃ L > (0:ℝ), ∃ p : E, Tendsto z atTop (𝓝 p) ∧
      ∀ (tags : ℕ → ℝ), Monotone tags → T ≤ tags 0 → ∀ m,
        ∑ j ∈ Finset.range m, ‖z (tags (j+1)) - z (tags j)‖ ≤
          L * Real.sqrt (h - V (tags 0) + C*R (tags 0) + Real.exp (-(tags 0))) + R (tags 0) := by
  let g (t : ℝ) := h - V t + C*R t
  let g' (t : ℝ) := -dV t - C*ε t
  have hg (t : ℝ) (ht : T ≤ t) : HasDerivAt g (g' t) t := by
    apply (((hV t ht).const_sub h).add ((hR t ht).const_mul C)).congr_deriv
    dsimp only [g']
    ring
  have hglim : Tendsto g atTop (𝓝 0) := by
    simpa only [g,sub_self,mul_zero,add_zero] using (hVlim.const_sub h).add (hRlim.const_mul C)
  have hm : AntitoneOn g (Ici T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have := hdiss t (interior_subset ht)
    dsimp only [g']
    linarith [mul_nonneg hc.le (sq_nonneg (d t))]
  have hn (t : ℝ) (ht : T ≤ t) : 0 ≤ g t :=
    le_of_tendsto hglim (eventually_atTop.2 ⟨t,fun s hs => hm ht (ht.trans hs) hs⟩)
  let q (t : ℝ) := Real.exp (-t)
  let S (t : ℝ) := Real.sqrt (g t + q t)
  let S' (t : ℝ) := (g' t - q t)/(2*S t)
  have hq (t : ℝ) : HasDerivAt q (-q t) t := by
    simpa only [q, mul_neg_one] using (hasDerivAt_neg t).exp
  have hSpos (t : ℝ) (ht : T ≤ t) : 0 < S t :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hn t ht) (Real.exp_pos _))
  have hS (t : ℝ) (ht : T ≤ t) : HasDerivAt S (S' t) t := by
    have hpos := add_pos_of_nonneg_of_pos (hn t ht) (Real.exp_pos (-t))
    simpa only [S,S',Pi.add_apply,sub_eq_add_neg] using ((hg t ht).add (hq t)).sqrt hpos.ne'
  let L := max 1 (max ((1+K)/c) (1+C*B))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  have hLc : 1+K ≤ L*c := (div_le_iff₀ hc).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hLB : 1+C*B ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hcmp (t : ℝ) (ht : T ≤ t) : d t ≤ -(L*S' t) := by
    have hSq : (S t)^2 = g t + q t := Real.sq_sqrt (add_nonneg (hn t ht) (Real.exp_pos _).le)
    have hgap' : h-V t ≤ K*(d t)^2 := by linarith only [(abs_le.mp (hgap t ht)).1]
    have htail : C*R t ≤ C*(B*q t) := mul_le_mul_of_nonneg_left (herr t ht) hC
    have htop : (S t)^2 ≤ K*(d t)^2 + (1+C*B)*q t := by
      dsimp only [g] at hSq
      linarith only [hSq,hgap',htail]
    change d t ≤ -(L*((g' t-q t)/(2*S t)))
    rw [← mul_div_assoc,← neg_div,le_div_iff₀ (mul_pos two_pos (hSpos t ht))]
    have hspeed := mul_le_mul_of_nonneg_left (hdiss t ht) hL.le
    have hcTerm := mul_le_mul_of_nonneg_right hLc (sq_nonneg (d t))
    have hqTerm := mul_le_mul_of_nonneg_right hLB (Real.exp_pos (-t)).le
    change (1+C*B)*q t ≤ L*q t at hqTerm
    dsimp only [g']
    nlinarith only [sq_nonneg (d t - S t), htop, hspeed, hcTerm, hqTerm]
  let H (t : ℝ) := L*S t + R t
  let H' (t : ℝ) := L*S' t - ε t
  have hHl : Tendsto H atTop (𝓝 0) := by
    have hsl : Tendsto S atTop (𝓝 0) := by
      simpa [S,q,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
        (hglim.add Real.tendsto_exp_neg_atTop_nhds_zero)
    simpa only [H,mul_zero,zero_add] using (hsl.const_mul L).add hRlim
  have hH (t : ℝ) (ht : T ≤ t) : HasDerivAt H (H' t) t := by
    simpa only [H,H',Pi.add_def,sub_eq_add_neg] using! ((hS t ht).const_mul L).add (hR t ht)
  have hs (t : ℝ) (ht : T ≤ t) : ‖v t‖ ≤ -(1 * H' t) := by
    dsimp only [H']
    linarith only [hvel t ht, hcmp t ht]
  obtain ⟨p,hp,_⟩ := HebbianPhaseLimit.phase_limit zero_lt_one hz hH hs hHl
  refine ⟨L,hL,p,hp,?_⟩
  intro tags htags ht m
  have hstep (j : ℕ) := HebbianPhaseLimit.interval_displacement hz hH hs
    (ht.trans (htags (Nat.zero_le j))) (htags (Nat.le_succ j))
  have hsum (l : ℕ) : ∑ j ∈ Finset.range l, ‖z (tags (j+1)) - z (tags j)‖ ≤
      H (tags 0) - H (tags l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,hstep l]
  have hHnonneg (t : ℝ) (ht' : T ≤ t) : 0 ≤ H t := by
    have hmono : AntitoneOn H (Ici T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun u hu => (hH u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hH u (interior_subset hu)).hasDerivWithinAt)
      intro u hu
      linarith [hs u (interior_subset hu),norm_nonneg (v u)]
    exact le_of_tendsto hHl (eventually_atTop.2 ⟨t,fun u hu => hmono ht' (ht'.trans hu) hu⟩)
  exact (hsum m).trans (sub_le_self _ (hHnonneg _ (ht.trans (htags (Nat.zero_le m)))))

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius

/-- Pointwise physical velocity at the retained state, before adding the
moving-frame forcing. -/
noncomputable def field {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (z : HebbianEnergyTaylor.State k n) : HebbianEnergyTaylor.State k n :=
  (rhsW A z.1 z.2, rhsM τ A z.1 z.2)

/-- The matrix rounding theorem supplies the gap from the physical active state.
The active path need not solve the unperturbed lower-dimensional equation. -/
theorem active_point {k n : ℕ} {τ a : ℝ} (hτ : τ ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {z v : ℝ → HebbianEnergyTaylor.State k n}
    {R ε dV : ℝ → ℝ} {h T c C B B₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hB₀ : 0 < B₀)
    (hbox : ∀ t ≥ T, (z t).2.PosDef ∧ ‖(z t).2‖ ≤ B₀ ∧ ‖(z t).2⁻¹‖ ≤ B₀ ∧ ‖(z t).1‖ ≤ B₀)
    (hz : ∀ t ≥ T, HasDerivAt z (v t) t)
    (hV : ∀ t ≥ T, HasDerivAt (fun s => HebbianEnergyTaylor.energy a A (z s)) (dV t) t)
    (hR : ∀ t ≥ T, HasDerivAt R (-ε t) t)
    (hRlim : Tendsto R atTop (𝓝 0))
    (hVlim : Tendsto (fun s => HebbianEnergyTaylor.energy a A (z s)) atTop (𝓝 h))
    (hfield : Tendsto (fun t => field τ A (z t)) atTop (𝓝 0))
    (herr : ∀ t ≥ T, R t ≤ B * Real.exp (-t))
    (hvel : ∀ t ≥ T, ‖v t‖ ≤ ‖field τ A (z t)‖ + ε t)
    (hdiss : ∀ t ≥ T, c * ‖field τ A (z t)‖ ^ 2 - C * ε t ≤ dV t) :
    ∃ p : HebbianEnergyTaylor.State k n, Tendsto z atTop (𝓝 p) ∧
      ∃ T₀ ≥ T, ∃ bound : ℝ, ∀ (tags : ℕ → ℝ), Monotone tags → T₀ ≤ tags 0 → ∀ m,
        ∑ j ∈ Finset.range m, ‖z (tags (j+1))-z (tags j)‖ ≤ bound := by
  let V (t : ℝ) := HebbianEnergyTaylor.energy a A (z t)
  let d (t : ℝ) := ‖field τ A (z t)‖
  obtain ⟨δ,hδ,L,hL,hr⟩ := HebbianPhysicalEnergyGap.approximation_by_levels (k:=k) a A hA τ hτ B₀ hB₀
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [d,norm_zero] using hfield.norm
  have hsmall : ∀ᶠ t in atTop, d t < δ := hd.eventually_lt_const hδ
  have hnear : ∀ᶠ t in atTop, ∃ q ∈ HebbianQuarticLevels.levels k hA,
      |V t-q| ≤ (L*d t)^2 := by
    filter_upwards [eventually_ge_atTop T,hsmall] with t ht hs
    obtain ⟨hp,hM,hi,hW⟩ := hbox t ht
    exact hr _ _ hp hM hi hW hs
  have hl : Tendsto (fun t => (L*d t)^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using (hd.const_mul L).pow 2
  obtain ⟨t₁,ht₁⟩ := eventually_atTop.mp
    (HebbianFiniteEnergyLevels.eventual_limit_level (HebbianQuarticLevels.levels k hA) hVlim hl hnear)
  let T₁ := max T t₁
  have hT {t : ℝ} (ht : T₁ ≤ t) : T ≤ t := (le_max_left T t₁).trans ht
  have hgap {t : ℝ} (ht : T₁ ≤ t) : |V t-h| ≤ L^2 * d t^2 := by
    simpa only [mul_pow] using ht₁ t ((le_max_right T t₁).trans ht)
  obtain ⟨K,hK,p,hp,hpart⟩ := forced_length (T:=T₁) (d:=d) hc hC
    (fun t ht => hz t (hT ht)) (fun t ht => hV t (hT ht)) (fun t ht => hR t (hT ht))
    hRlim hVlim (fun t ht => herr t (hT ht)) (fun t ht => hvel t (hT ht))
    (fun t ht => hdiss t (hT ht)) (fun _ ht => hgap ht)
  refine ⟨p,hp,T₁,le_max_left ..,K * Real.sqrt (h-V T₁+C*R T₁+Real.exp (-T₁))+R T₁,?_⟩
  intro tags hm hs m
  let τs : ℕ → ℝ := fun i => Nat.casesOn i T₁ tags
  have hmono : Monotone τs := monotone_nat_of_le_succ (fun i => by
    cases i with
    | zero => exact hs
    | succ j => exact hm (Nat.le_succ j))
  have hbound := hpart τs hmono (le_refl _) (m+1)
  rw [Finset.sum_range_succ'] at hbound
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hbound

end HebbianForcedActiveLength

import Mathlib

/-!
# Barrier comparison by upper tests

At an eigenvalue collision the least eigenvalue of a smooth symmetric matrix
curve need not be differentiable. A fixed minimizing unit vector at a contact
time gives a differentiable Rayleigh quotient touching the least eigenvalue
from above. The theorems below only require continuity of the scalar curve.
-/

namespace HebbianBarrierComparison

open Set Filter
open scoped Topology

/-- A continuous function starting positive stays positive when every later
zero has a differentiable upper support with strictly positive derivative. -/
theorem no_downcrossing {f : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn f (Ici T)) (h0 : 0 < f T)
    (htest : ∀ x, T < x → f x = 0 →
      ∃ g : ℝ → ℝ, ∃ d : ℝ, g x = 0 ∧
        (∀ y ∈ Icc T x, f y ≤ g y) ∧ HasDerivAt g d x ∧ 0 < d)
    {t : ℝ} (ht : T ≤ t) : 0 < f t := by
  by_contra! hbad
  have hit {u : ℝ} (hu : T ≤ u) (hu' : f u ≤ 0) :
      ∃ y ∈ Icc T u, f y = 0 :=
    intermediate_value_Icc' hu (hc.mono Icc_subset_Ici_self) ⟨hu', h0.le⟩
  obtain ⟨z, hz, hzero⟩ := hit ht hbad
  let zeros := Icc T t ∩ f ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed zeros :=
    (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact zeros := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isLeast ⟨z, hz, hzero⟩
  have hxI : x ∈ Icc T t := hx.1
  have hfx : f x = 0 := hx.2
  have hTx : T < x := lt_of_le_of_ne hxI.1 (by rintro rfl; linarith)
  have hbefore {y : ℝ} (hTy : T ≤ y) (hyx : y < x) : 0 < f y := by
    by_contra! hn
    obtain ⟨w, hw, hw0⟩ := hit hTy hn
    have hmem : w ∈ zeros := ⟨⟨hw.1, hw.2.trans (hyx.le.trans hxI.2)⟩, hw0⟩
    exact (not_lt_of_ge (hmin hmem)) (hw.2.trans_lt hyx)
  obtain ⟨g,d,hgx,hupper,hd,hdpos⟩ := htest x hTx hfx
  have slope_pos : ∀ᶠ y in 𝓝[<] x, 0 < slope g x y :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually (eventually_gt_nhds hdpos)
  have afterT : ∀ᶠ y in 𝓝[<] x, T < y :=
    (eventually_gt_nhds hTx).filter_mono nhdsWithin_le_nhds
  have left : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
  obtain ⟨y, hTy, hyx, hs⟩ := (afterT.and (left.and slope_pos)).exists
  have hgy : 0 < g y := (hbefore hTy.le hyx).trans_le (hupper y ⟨hTy.le, hyx.le⟩)
  rw [slope_def_field, hgx, sub_zero] at hs
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hgy.le (sub_nonpos.mpr hyx.le))) hs

/-- A constant floor below the forcing equilibrium is protected whenever the
forcing is available above a decreasing gate B. The test derivative only has
to obey the ODE lower bound at a prospective first contact. -/
theorem protected_floor {m B : ℝ → ℝ} {T floor ℓ τ : ℝ}
    (hc : ContinuousOn m (Ici T)) (hτ : 0 < τ)
    (habove : floor < m T) (hforce : floor < τ * ℓ)
    (hgate : ∀ t, T < t → B t ≤ floor)
    (htest : ∀ x, T < x → B x ≤ m x →
      ∃ q : ℝ → ℝ, ∃ d : ℝ, q x = m x ∧
        (∀ y ∈ Icc T x, m y ≤ q y) ∧ HasDerivAt q d x ∧ ℓ - m x / τ ≤ d)
    {t : ℝ} (ht : T ≤ t) : floor < m t := by
  have hpos : 0 < m t - floor := by
    apply no_downcrossing (f := fun u => m u - floor)
      (hc.sub continuousOn_const) (sub_pos.mpr habove) _ ht
    intro x hx hzero
    have hxval := sub_eq_zero.mp hzero
    obtain ⟨q,d,hq,hupper,hd,hbound⟩ := htest x hx (hxval ▸ hgate x hx)
    refine ⟨fun y => q y - floor,d,?_,?_,hd.sub_const _,?_⟩
    · simp [hq, hxval]
    · exact fun y hy => sub_le_sub_right (hupper y hy) _
    · apply lt_of_lt_of_le _ hbound
      apply sub_pos.mpr
      exact (div_lt_iff₀ hτ).mpr (by simpa [hxval, mul_comm] using hforce)
  exact sub_pos.mp hpos

/-- Compare against any exact affine-ODE solution. Shift its graph down by
epsilon to give strict positive slope at any hypothetical first contact. -/
theorem affine_comparison {m r : ℝ → ℝ} {T ℓ τ : ℝ}
    (hc : ContinuousOn m (Ici T)) (hrc : ContinuousOn r (Ici T))
    (hτ : 0 < τ) (h0 : r T ≤ m T)
    (hr : ∀ x, T < x → HasDerivAt r (ℓ - r x / τ) x)
    (htest : ∀ x, T < x →
      ∃ q : ℝ → ℝ, ∃ d : ℝ, q x = m x ∧
        (∀ y ∈ Icc T x, m y ≤ q y) ∧ HasDerivAt q d x ∧ ℓ - m x / τ ≤ d)
    {t : ℝ} (ht : T ≤ t) : r t ≤ m t := by
  by_contra! hbad
  let ε := (r t - m t) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hinit : 0 < m T - r T + ε := by linarith
  have hpos : 0 < m t - r t + ε := by
    apply no_downcrossing (f := fun u => m u - r u + ε)
      ((hc.sub hrc).add continuousOn_const) hinit _ ht
    intro x hx hz
    obtain ⟨q,d,hq,hu,hd,hbound⟩ := htest x hx
    refine ⟨fun y => q y - r y + ε, d - (ℓ - r x / τ), ?_, ?_,
      ((hd.sub (hr x hx)).add_const ε), ?_⟩
    · simpa [hq] using hz
    · intro y hy
      change m y - r y + ε ≤ q y - r y + ε
      linarith [hu y hy]
    · change m x - r x + ε = 0 at hz
      have hg : m x / τ < r x / τ := (div_lt_div_iff_of_pos_right hτ).mpr (by linarith)
      linarith
  dsimp [ε] at hpos
  linarith

/-- With B(u)=b exp(-2u), strict clearance of the gate below the forcing
equilibrium gives both continued clearance and a quantitative spectral floor.
The upper-test hypothesis can be supplied by fixed-vector Rayleigh quotients. -/
theorem exponential_gate_comparison {m : ℝ → ℝ} {T b ℓ τ t : ℝ}
    (hc : ContinuousOn m (Ici T)) (hτ : 0 < τ) (hb : 0 ≤ b)
    (hinit : b * Real.exp (-2*T) < m T)
    (hmargin : b * Real.exp (-2*T) < τ*ℓ)
    (htest : ∀ x, T < x → b * Real.exp (-2*x) ≤ m x →
      ∃ q : ℝ → ℝ, ∃ d : ℝ, q x = m x ∧
        (∀ y ∈ Icc T x, m y ≤ q y) ∧ HasDerivAt q d x ∧ ℓ - m x / τ ≤ d)
    (ht : T ≤ t) :
    b * Real.exp (-2*t) < m t ∧
    τ*ℓ + (m T - τ*ℓ) * Real.exp ((T-t)/τ) ≤ m t := by
  let B (x : ℝ) := b * Real.exp (-2*x)
  have hdec (x : ℝ) (hx : T ≤ x) : B x ≤ B T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hb
  have hprotected (x : ℝ) (hx : T ≤ x) : B T < m x :=
    protected_floor (B := B) hc hτ hinit hmargin (fun u hu => hdec u hu.le) htest hx
  refine ⟨(hdec t ht).trans_lt (hprotected t ht), ?_⟩
  let r (u : ℝ) := τ*ℓ + (m T - τ*ℓ) * Real.exp ((T-u)/τ)
  apply affine_comparison (r := r) (ℓ := ℓ) (τ := τ) hc (by dsimp [r]; fun_prop) hτ (by simp [r])
  · intro u _
    have hu := ((((hasDerivAt_id u).const_sub T).div_const τ).exp.const_mul (m T - τ*ℓ)).const_add (τ*ℓ)
    apply hu.congr_deriv
    dsimp [r]
    field_simp
    ring
  · intro u hu
    exact htest u hu ((hdec u hu.le).trans (hprotected u hu.le).le)
  · exact ht

/-- If no eventual strictly positive floor exists, the least-eigenvalue
candidate cannot cross above the exponential gate after it has dropped
below the forcing equilibrium. No differentiability of m is assumed. -/
theorem collapse_below_exponential_gate {m : ℝ → ℝ} {T b ℓ τ : ℝ}
    (hc : ContinuousOn m (Ici T)) (hτ : 0 < τ) (hb : 0 < b)
    (hmargin : b * Real.exp (-2*T) < τ*ℓ)
    (htest : ∀ x, T < x → b * Real.exp (-2*x) ≤ m x →
      ∃ q : ℝ → ℝ, ∃ d : ℝ, q x = m x ∧
        (∀ y ∈ Icc T x, m y ≤ q y) ∧ HasDerivAt q d x ∧ ℓ - m x / τ ≤ d)
    (hsmall : ∀ δ > (0:ℝ), ∀ s ≥ T, ∃ u ≥ s, m u < δ)
    {t : ℝ} (ht : T ≤ t) : m t ≤ b * Real.exp (-2*t) := by
  by_contra! hent
  let B (x : ℝ) := b * Real.exp (-2*x)
  have hdec {x y : ℝ} (hxy : x ≤ y) : B y ≤ B x :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hb.le
  obtain ⟨u, htu, hbad⟩ := hsmall (B t) (mul_pos hb (Real.exp_pos _)) t ht
  have hstay : B t < m u := by
    apply protected_floor (T := t) (B := B) (ℓ := ℓ) (τ := τ)
      (hc.mono (Ici_subset_Ici.mpr ht)) hτ hent ((hdec ht).trans_lt hmargin)
      (fun x hx => hdec hx.le) _ htu
    intro x hx hg
    obtain ⟨q,d,hq,hu,hd,hbnd⟩ := htest x (ht.trans_lt hx) hg
    exact ⟨q,d,hq,fun y hy => hu y ⟨ht.trans hy.1, hy.2⟩,hd,hbnd⟩
  exact (not_lt_of_ge hstay.le) hbad

end HebbianBarrierComparison

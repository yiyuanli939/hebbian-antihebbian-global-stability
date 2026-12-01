import HebbianCenteredCone

namespace HebbianVarianceWitness

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianClosedPersistence HebbianCenteredCone

variable {k n : ℕ} {τ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private def U (k : ℕ) : Set (Fin k → ℝ) := {v | v ⬝ᵥ v = 1}
private def q (Y : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) := v ⬝ᵥ (Y *ᵥ v)

private theorem unit_closed : IsClosed (U k) := by
  apply isClosed_eq _ continuous_const
  fun_prop

private theorem unit_compact : IsCompact (U k) := by
  let L : Fin k → ℝ := fun _ => -1
  let H : Fin k → ℝ := fun _ => 1
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := L) (b := H)) unit_closed
  intro v hv
  have hh (i : Fin k) : v i*v i ≤ 1 := by
    apply le_trans (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))
    exact le_of_eq hv
  constructor <;> intro i <;> dsimp [L,H] <;> nlinarith [hh i,sq_nonneg (v i-1),sq_nonneg (v i+1)]

private theorem unit_nonempty (hk : 0 < k) : (U k).Nonempty := by
  let i : Fin k := ⟨0,hk⟩
  refine ⟨Pi.single i 1,?_⟩
  change (Pi.single i (1:ℝ)) ⬝ᵥ Pi.single i 1 = 1
  simp

private theorem q_smul (Y : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) (v : Fin k → ℝ) :
    q Y (s • v) = s^2*q Y v := by
  simp only [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem qexpand (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) (c : ℝ) :
    q (centeredDefect τ c X Y) v = q (HebbianGlobalBounds.defect τ X Y) v +
      4*τ*c*q Y v-2*τ*c^2*(v ⬝ᵥ v) := by
  simp only [q, centeredDefect, HebbianGlobalBounds.defect, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- On a Euclidean unit vector v, the score is its Gram quadratic form minus
twice the timescale times the variance of the feedback matrix in that direction. -/
def score (τ : ℝ) (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) := v ⬝ᵥ (HebbianGlobalBounds.defect τ X Y *ᵥ v) + 2*τ*(v ⬝ᵥ (Y *ᵥ v))^2

private theorem score_gap (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) (hv : v ∈ U k) (c : ℝ) :
    score τ X Y v - q (centeredDefect τ c X Y) v = 2*τ*(c-q Y v)^2 := by
  change v ⬝ᵥ v = 1 at hv
  rw [qexpand,hv]
  dsimp [score,q]
  ring

private theorem exact_center (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) (hv : v ∈ U k) : q (centeredDefect τ (q Y v) X Y) v = score τ X Y v := by
  have h := score_gap (τ := τ) X Y v hv (q Y v)
  linarith [show q Y v-q Y v=0 by ring]

private theorem score_cont (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (score τ X Y) := by unfold score; fun_prop

/-- Strict positivity in every direction at initialization suffices; the optimizing
center can be chosen separately for each direction. -/
theorem tail_from_positive_variance_score (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (h0 : ∀ v, v ⬝ᵥ v = 1 → 0 < score τ (Matrix.of (W 0)) (Matrix.of (M 0)) v) :
    TailFloor τ ℓ M := by
  classical
  let X := Matrix.of (W 0)
  let Y := Matrix.of (M 0)
  obtain ⟨u,hu,hmin⟩ := unit_compact.exists_isMinOn (unit_nonempty hk) (score_cont (τ := τ) X Y).continuousOn
  have hcont : Continuous (q Y) := by unfold q; fun_prop
  obtain ⟨z,hz,hmax⟩ := unit_compact.exists_isMaxOn (unit_nonempty hk) hcont.continuousOn
  let δ := score τ X Y u
  let B := q Y z
  have hδ : 0 < δ := h0 u hu
  have hpos (w : Fin k → ℝ) : 0 ≤ q Y w := by
    simpa only [q,Y,star_trivial] using (sol 0 le_rfl).1.posSemidef.dotProduct_mulVec_nonneg w
  have hall (v : Fin k → ℝ) : ∃ c : ℝ, 0 ≤ c ∧ c ≤ B ∧ δ*(v ⬝ᵥ v) ≤ q (centeredDefect τ c X Y) v := by
    by_cases hv : v = 0
    · refine ⟨0,le_rfl,hpos z,?_⟩
      simp [hv,q]
    have hr : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial,Matrix.one_mulVec] using
        (Matrix.PosDef.one (R := ℝ) (n := Fin k)).dotProduct_mulVec_pos hv
    let a := (Real.sqrt (v ⬝ᵥ v))⁻¹
    have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hr)
    have hnorm : a^2*(v ⬝ᵥ v) = 1 := by
      rw [show a^2 = (v ⬝ᵥ v)⁻¹ by dsimp [a]; rw [inv_pow,Real.sq_sqrt hr.le],
        inv_mul_cancel₀ hr.ne']
    let w := a • v
    have hw : w ∈ U k := by
      change (a • v) ⬝ᵥ (a • v) = 1
      simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul,pow_two,mul_assoc] using hnorm
    refine ⟨q Y w,hpos w,hmax hw,?_⟩
    have hh : δ ≤ q (centeredDefect τ (q Y w) X Y) w := (hmin hw).trans_eq (exact_center X Y w hw).symm
    change δ ≤ q (centeredDefect τ (q Y w) X Y) (a • v) at hh
    rw [q_smul] at hh
    apply le_of_mul_le_mul_left (a := a^2) _ (sq_pos_of_pos ha)
    calc a^2*(δ*(v ⬝ᵥ v)) = δ*(a^2*(v ⬝ᵥ v)) := by ring
         _ ≤ _ := by simpa only [hnorm,mul_one] using hh
  obtain ⟨β,hβ,hgram⟩ := relative_gram_from_bounded_centers hτ hhalf hA sol hδ hall
  exact tail_from_relative_gram hτ hhalf hA sol hℓ hAlo hβ hgram

/-- The exponentially weighted directional variance score is nondecreasing. -/
theorem weighted_score_monotone (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {v : Fin k → ℝ} (hv : v ⬝ᵥ v = 1) :
    MonotoneOn (fun t => Real.exp (4*t)*score τ (Matrix.of (W t)) (Matrix.of (M t)) v) (Ici 0) := by
  intro s hs t ht hst
  let a := q (Matrix.of (M s)) v
  have ha : 0 ≤ a := by simpa only [a,q,star_trivial] using (sol s hs).1.posSemidef.dotProduct_mulVec_nonneg v
  let c := a / Real.exp (-s/τ)
  have hc : 0 ≤ c := div_nonneg ha (Real.exp_pos _).le
  have hh := weighted_centered_monotone hτ hhalf hA sol hc v hs ht hst
  have he : c*Real.exp (-s/τ) = a := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  dsimp only at hh
  rw [he] at hh
  have hgap := score_gap (τ := τ) (Matrix.of (W t)) (Matrix.of (M t)) v hv (c*Real.exp (-t/τ))
  calc Real.exp (4*s)*score τ (Matrix.of (W s)) (Matrix.of (M s)) v =
       Real.exp (4*s)*q (centeredDefect τ a (Matrix.of (W s)) (Matrix.of (M s))) v := by rw [exact_center _ _ _ hv]
       _ ≤ Real.exp (4*t)*q (centeredDefect τ (c*Real.exp (-t/τ)) (Matrix.of (W t)) (Matrix.of (M t))) v := hh
       _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (by positivity : 0 ≤ 2*τ) (sq_nonneg (c*Real.exp (-t/τ)-q (Matrix.of (M t)) v))]) (Real.exp_pos _).le

/-- Failure of persistence requires one Euclidean unit direction whose Gram energy
is no larger than twice the timescale times its feedback variance at every time. -/
theorem fixed_variance_witness (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ) (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hn : ¬ TailFloor τ ℓ M) :
    ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ ∀ t ≥ 0,
      score τ (Matrix.of (W t)) (Matrix.of (M t)) v ≤ 0 := by
  let S (t : Ici (0:ℝ)) : Set (Fin k → ℝ) :=
    U k ∩ {v | score τ (Matrix.of (W t)) (Matrix.of (M t)) v ≤ 0}
  have hne (t : Ici (0:ℝ)) : (S t).Nonempty := by
    by_contra hempty
    apply hn
    have hpos (v : Fin k → ℝ) (hv : v ⬝ᵥ v = 1) : 0 < score τ (Matrix.of (W t)) (Matrix.of (M t)) v := by
      by_contra! hle
      exact hempty ⟨v,hv,hle⟩
    obtain ⟨T,hT,hh⟩ := tail_from_positive_variance_score hk hτ hhalf hA
      (HebbianEigenvolumePersistence.shifted_solution sol t.2) hℓ hAlo (by simpa using hpos)
    refine ⟨t+T,add_nonneg t.2 hT,?_⟩
    intro s hs v
    simpa only [show (t:ℝ)+(s-t)=s by ring, show s-t-T=s-(t+T) by ring] using hh (s-t) (by linarith) v
  have hsub {s t : Ici (0:ℝ)} (hst : s ≤ t) : S t ⊆ S s := by
    intro v hv
    refine ⟨hv.1,?_⟩
    have hh := weighted_score_monotone hτ hhalf hA sol hv.1 s.2 t.2 hst
    exact nonpos_of_mul_nonpos_right (hh.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hv.2)) (Real.exp_pos _)
  have hc (t : Ici (0:ℝ)) : IsClosed {v | score τ (Matrix.of (W t)) (Matrix.of (M t)) v ≤ 0} :=
    isClosed_le (score_cont _ _) continuous_const
  let _ : Nonempty (Ici (0:ℝ)) := ⟨⟨0,by simp⟩⟩
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun i j => ⟨max i j,hsub (le_max_left _ _),hsub (le_max_right _ _)⟩) hne
    (fun t => unit_compact.inter_right (hc t)) (fun t => unit_closed.inter (hc t))
  have hx := mem_iInter.mp hv
  exact ⟨v,(hx ⟨0,by simp⟩).1,fun t ht => (hx ⟨t,ht⟩).2⟩

end HebbianVarianceWitness

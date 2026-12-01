import HebbianEigenvolume

namespace HebbianCompetingVolumes

open Set Matrix OMA.S_aist_hebbian_antihebbian_global_stability HebbianEigenvolume

variable {k n : ℕ} {τ a b : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
  {E F : Matrix (Fin n) (Fin k) ℝ}

private theorem log_volume_deriv (sol : IsSolution τ A W M)
    (ha : 0 ≤ a) (hE : A * E = a • E) (h0 : vol W E 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Real.log (vol W E s ^ 2))
      (4 * (a * (Matrix.of (M t))⁻¹.trace - k)) (Ici 0) t := by
  have hn := vol_ne_zero sol ha hE h0 ht
  apply (((vol_deriv sol hE ht).pow 2).log (pow_ne_zero 2 hn)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- For full observed minors of two distinct input eigenspaces the common feedback
trace cancels, yielding an exact affine law in time with no timescale restriction. -/
theorem log_volume_competition (sol : IsSolution τ A W M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : A * E = a • E) (hF : A * F = b • F)
    (hE0 : vol W E 0 ≠ 0) (hF0 : vol W F 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    a * Real.log (vol W F t ^ 2) - b * Real.log (vol W E t ^ 2) =
      a * Real.log (vol W F 0 ^ 2) - b * Real.log (vol W E 0 ^ 2) -
        4 * (k : ℝ) * (a-b) * t := by
  let j := fun s => a * Real.log (vol W F s ^ 2) - b * Real.log (vol W E s ^ 2) +
    (4 * (k : ℝ) * (a-b)) * s
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt j 0 (Ici 0) s := by
    have h₁ := (log_volume_deriv sol hb hF hF0 hs).const_mul a
    have h₂ := (log_volume_deriv sol ha hE hE0 hs).const_mul b
    have h₃ := (hasDerivWithinAt_id s (Ici 0)).const_mul (4 * (k:ℝ) * (a-b))
    apply ((h₁.sub h₂).add h₃).congr_deriv
    ring
  have hmono : MonotoneOn j (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    exact fun _ _ => le_rfl
  have hanti : AntitoneOn j (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    exact fun _ _ => le_rfl
  have hsame := le_antisymm (hanti (a:=0) (b:=t) (by simp) ht ht)
    (hmono (a:=0) (b:=t) (by simp) ht ht)
  dsimp [j] at hsame
  linarith

/-- Exact simultaneous return of the magnitudes of two initially nonzero
eigenspace minors is impossible at every positive time. This also excludes
return modulo an orthogonal output change of coordinates. -/
theorem no_joint_volume_return (sol : IsSolution τ A W M)
    (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b < a)
    (hE : A * E = a • E) (hF : A * F = b • F)
    (hE0 : vol W E 0 ≠ 0) (hF0 : vol W F 0 ≠ 0) {t : ℝ} (ht : 0 < t) :
    ¬ (vol W E t ^ 2 = vol W E 0 ^ 2 ∧ vol W F t ^ 2 = vol W F 0 ^ 2) := by
  rintro ⟨h₁,h₂⟩
  have h := log_volume_competition sol ha hb hE hF hE0 hF0 ht.le
  rw [h₁,h₂] at h
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < 4 * (k : ℝ) * (a-b) * t := by positivity [sub_pos.mpr hab]
  linarith

/-- Whenever the higher-eigenvalue minor is bounded, the square of the lower
minor is bounded explicitly by a decaying exponential (if k>0 and b<a). -/
theorem lower_volume_exp_bound (sol : IsSolution τ A W M)
    (ha : 0 < a) (hb : 0 ≤ b) (hE : A * E = a • E) (hF : A * F = b • F)
    (hE0 : vol W E 0 ≠ 0) (hF0 : vol W F 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    {C : ℝ} (hcap : vol W E t ^ 2 ≤ C) :
    vol W F t ^ 2 ≤ Real.exp ((a * Real.log (vol W F 0 ^ 2) +
      b * (Real.log C - Real.log (vol W E 0 ^ 2)) - 4 * k * (a-b) * t) / a) := by
  have hv := log_volume_competition sol ha.le hb hE hF hE0 hF0 ht
  have he := sq_pos_of_ne_zero (vol_ne_zero sol ha.le hE hE0 ht)
  have hf := sq_pos_of_ne_zero (vol_ne_zero sol hb hF hF0 ht)
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log he hcap) hb
  rw [← Real.exp_log hf]
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ ha).mpr
  linarith

#print axioms lower_volume_exp_bound
#print axioms log_volume_competition
#print axioms no_joint_volume_return

end HebbianCompetingVolumes

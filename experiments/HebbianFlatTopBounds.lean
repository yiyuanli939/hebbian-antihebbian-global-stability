import Mathlib

/-!
Algebraic estimates for the case where the largest k covariance eigenvalues
all coincide. Work in units where that common eigenvalue is one.
-/

namespace HebbianFlatTop

/-- Contribution of an eigenvalue of the recurrent weight matrix to the energy. -/
noncomputable def potential (m : ℝ) : ℝ := m^3 / 3 - m^2 / 2 + 1 / 6

theorem potential_factor (m : ℝ) :
    potential m = (m - 1)^2 * (2*m + 1) / 6 := by
  unfold potential
  ring

theorem potential_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ potential m := by
  rw [potential_factor]
  positivity

/-- Contribution of that eigenvalue to minus one quarter of the energy derivative. -/
noncomputable def dissipation (m : ℝ) : ℝ := m^3 - m^2 + m⁻¹ - 1

theorem dissipation_factor {m : ℝ} (hm : 0 < m) :
    dissipation m = (m - 1)^2 * (m^2 + m + 1) / m := by
  unfold dissipation
  field_simp
  ring

/-- A uniform lower bound, using m + 1/m ≥ 2. -/
theorem dissipation_ge_square {m : ℝ} (hm : 0 < m) :
    3 * (m - 1)^2 ≤ dissipation m := by
  rw [dissipation_factor hm, le_div_iff₀ hm]
  nlinarith [sq_nonneg ((m - 1)^2)]

theorem dissipation_zero_iff {m : ℝ} (hm : 0 < m) :
    dissipation m = 0 ↔ m = 1 := by
  constructor
  · intro h
    have := dissipation_ge_square hm
    nlinarith [sq_nonneg (m - 1)]
  · rintro rfl
    norm_num [dissipation]

/-- Finite spectral sum estimate for the recurrent matrix. -/
theorem sum_dissipation_ge {k : ℕ} (m : Fin k → ℝ) (hm : ∀ i, 0 < m i) :
    3 * ∑ i, (m i - 1)^2 ≤ ∑ i, dissipation (m i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => dissipation_ge_square (hm i)

/-- Quadratic energy of one entry (h,m) of the linearized quotient variables
H = YYᵀ − I and N = M − I. It is scaled to have derivative −12(h²+m²). -/
def blockEnergy (τ h m : ℝ) : ℝ :=
  (5+2*τ)*h^2 - 12*τ*h*m + 2*τ*(1+4*τ)*m^2

theorem blockEnergy_squares (τ h m : ℝ) :
    (5+2*τ)*blockEnergy τ h m =
      ((5+2*τ)*h - 6*τ*m)^2 + 2*τ*(5+4*τ+8*τ^2)*m^2 := by
  unfold blockEnergy
  ring

theorem blockEnergy_pos {τ h m : ℝ} (hτ : 0 < τ) (hne : h ≠ 0 ∨ m ≠ 0) :
    0 < blockEnergy τ h m := by
  have hp : 0 < 5+2*τ := by positivity
  apply (mul_pos_iff_of_pos_left hp).mp
  rw [blockEnergy_squares]
  by_cases hm : m = 0
  · have hh : h ≠ 0 := hne.resolve_right (not_not_intro hm)
    simpa [hm] using sq_pos_of_ne_zero (mul_ne_zero hp.ne' hh)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (sq_pos_of_ne_zero hm))

/-- Along h' = −4m and m' = (h − 3m)/τ the energy strictly dissipates. -/
theorem blockEnergy_deriv {τ : ℝ} (hτ : 0 < τ) {h m : ℝ → ℝ} {t : ℝ}
    (dh : HasDerivAt h (-4 * m t) t)
    (dm : HasDerivAt m ((h t - 3*m t)/τ) t) :
    HasDerivAt (fun u => blockEnergy τ (h u) (m u)) (-12*((h t)^2+(m t)^2)) t := by
  have d := (((dh.pow 2).const_mul (5+2*τ)).sub
    (((dh.const_mul (12*τ)).mul dm))).add ((dm.pow 2).const_mul (2*τ*(1+4*τ)))
  apply d.congr_deriv
  norm_num
  field_simp
  ring

/-- The complementary column modes z' = 2(d−1)z decay when their eigenvalues d are below one. -/
theorem complement_energy_deriv {z : ℝ → ℝ} {d t : ℝ}
    (dz : HasDerivAt z (2*(d-1)*z t) t) :
    HasDerivAt (fun u => (z u)^2) (-4*(1-d)*(z t)^2) t := by
  apply (dz.pow 2).congr_deriv
  norm_num
  ring

/-- Sum all entries of the coupled linearized block and all complementary column modes.
The two finite sets can have different sizes (matrix entries indexed independently). -/
theorem quotient_energy_deriv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {τ t : ℝ} (hτ : 0 < τ) (h m : ι → ℝ → ℝ) (z : κ → ℝ → ℝ) (d : κ → ℝ)
    (dh : ∀ i, HasDerivAt (h i) (-4*m i t) t)
    (dm : ∀ i, HasDerivAt (m i) ((h i t - 3*m i t)/τ) t)
    (dz : ∀ i, HasDerivAt (z i) (2*(d i-1)*z i t) t) :
    HasDerivAt (fun u => (∑ i, blockEnergy τ (h i u) (m i u)) + ∑ i, (z i u)^2)
      ((∑ i, -12*((h i t)^2+(m i t)^2)) + ∑ i, -4*(1-d i)*(z i t)^2) t := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => blockEnergy_deriv hτ (dh i) (dm i)).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => complement_energy_deriv (dz i))

/-- The spectral gap gives a uniform bound on dissipation from complementary modes. -/
theorem complement_dissipation_ge {ι : Type*} [Fintype ι]
    (z d : ι → ℝ) {gap : ℝ} (hgap : ∀ i, gap ≤ 1-d i) :
    4*gap * ∑ i, (z i)^2 ≤ ∑ i, 4*(1-d i)*(z i)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by linarith [hgap i]) (sq_nonneg _)

/-- Express the complementary trace term of the nonlinear Lyapunov derivative
in eigenbases of M and of the complementary covariance block. -/
theorem complement_trace {k l : ℕ} (m : Fin k → ℝ) (d : Fin l → ℝ)
    (Z : Matrix (Fin k) (Fin l) ℝ) :
    Matrix.trace (Matrix.diagonal (fun i => (m i)⁻¹) * Z *
      Matrix.diagonal (fun j => d j * (1-d j)) * Z.transpose) =
      ∑ i, ∑ j, (m i)⁻¹ * d j * (1-d j) * (Z i j)^2 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change _ * _ * Z i j = _
  ring

/-- With positive definite M and 0<d<1, the trace controls every complementary
entry; its strict zero test follows directly from this sum-of-squares formula. -/
theorem complement_trace_zero_iff {k l : ℕ} (m : Fin k → ℝ) (d : Fin l → ℝ)
    (Z : Matrix (Fin k) (Fin l) ℝ) (hm : ∀ i, 0 < m i)
    (hd : ∀ j, 0 < d j) (hd1 : ∀ j, d j < 1) :
    Matrix.trace (Matrix.diagonal (fun i => (m i)⁻¹) * Z *
      Matrix.diagonal (fun j => d j * (1-d j)) * Z.transpose) = 0 ↔ Z = 0 := by
  rw [complement_trace]
  have hc (i j) : 0 < (m i)⁻¹ * d j * (1-d j) :=
    mul_pos (mul_pos (inv_pos.mpr (hm i)) (hd j)) (sub_pos.mpr (hd1 j))
  have hn (i j) : 0 ≤ (m i)⁻¹ * d j * (1-d j) * (Z i j)^2 :=
    mul_nonneg (hc i j).le (sq_nonneg _)
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j).mp h i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn i j).mp hi j (Finset.mem_univ j)
    simpa using (mul_eq_zero.mp hij).resolve_left (hc i j).ne'
  · rintro rfl
    simp

end HebbianFlatTop

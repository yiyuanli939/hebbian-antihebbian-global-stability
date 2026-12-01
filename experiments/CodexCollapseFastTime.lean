import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed-energy comparison for collapsing rows

These lemmas formalize the scalar comparison in section 3 of
`HebbianGeneralCollapse.md`. The two inputs `a,b` are the squared
Frobenius norms of the positive and negative spectral components.
Time below is the original time. Its exponentially increasing growth
coefficient reflects the shrinking small feedback block.
-/

namespace CodexCollapseFastTime

open Set

/-- A bounded function with nonnegative derivative which dominates
a positive multiple of the function itself must be nonpositive. -/
theorem bounded_growth_nonpos {v v' : ℝ → ℝ} {T K c : ℝ}
    (hc : 0 < c) (hd : ∀ t ≥ T, HasDerivAt v (v' t) t)
    (hb : ∀ t ≥ T, v t ≤ K) (hp : ∀ t ≥ T, 0 ≤ v' t)
    (hg : ∀ t ≥ T, c * v t ≤ v' t) {t : ℝ} (ht : T ≤ t) :
    v t ≤ 0 := by
  have mono : MonotoneOn v (Ici T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hp x (interior_subset hx))
  by_contra! h
  let rate := c * v t
  have hrate : 0 < rate := mul_pos hc h
  let s := t + (K - v t + 1) / rate
  have hs : t ≤ s := by
    dsimp [s]
    have : 0 ≤ K - v t + 1 := by linarith [hb t ht]
    linarith [div_nonneg this hrate.le]
  have hbnd : rate * (s - t) ≤ v s - v t := by
    apply (convex_Ici t).mul_sub_le_image_sub_of_le_deriv
      (fun x hx => (hd x (ht.trans hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (ht.trans (interior_subset hx))).differentiableAt.differentiableWithinAt)
      _ t (mem_Ici.mpr (le_refl t)) s (mem_Ici.mpr hs) hs
    intro x hx
    have htx : t ≤ x := interior_subset hx
    rw [(hd x (ht.trans htx)).deriv]
    exact (mul_le_mul_of_nonneg_left (mono ht (ht.trans htx) htx) hc.le).trans (hg x (ht.trans htx))
  have heq : rate * (s-t) = K - v t + 1 := by
    dsimp [s]
    field_simp [hrate.ne']
    ring
  linarith [hb s (ht.trans hs)]

/-- Two signed quadratic derivative bounds force the decaying cone and a
superexponential bound on the entire squared row amplitude. -/
theorem signed_energy_capture {a b vh' v₁' : ℝ → ℝ} {T K c : ℝ}
    (hc : 0 < c) (ha : ∀ t ≥ T, 0 ≤ a t) (hb : ∀ t ≥ T, 0 ≤ b t)
    (hK : ∀ t ≥ T, a t + b t ≤ K)
    (dh : ∀ t ≥ T, HasDerivAt (fun s => a s - b s / 2) (vh' t) t)
    (d₁ : ∀ t ≥ T, HasDerivAt (fun s => a s - b s) (v₁' t) t)
    (gh : ∀ t ≥ T, c * Real.exp (2*t) * (a t + b t) ≤ vh' t)
    (g₁ : ∀ t ≥ T, c * Real.exp (2*t) * (a t + b t) ≤ v₁' t)
    {t : ℝ} (ht : T ≤ t) :
    a t ≤ b t / 2 ∧
    a t + b t ≤ 3 * (b T - a T) *
      Real.exp ((c/2) * (Real.exp (2*T) - Real.exp (2*t))) := by
  have hcone (s : ℝ) (hs : T ≤ s) : a s - b s / 2 ≤ 0 := by
    refine bounded_growth_nonpos (c := c * Real.exp (2*T)) (K := K)
      (mul_pos hc (Real.exp_pos _)) dh ?_ ?_ ?_ hs
    · intro u hu
      linarith [hb u hu, hK u hu]
    · intro u hu
      exact (mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)
        (add_nonneg (ha u hu) (hb u hu))).trans (gh u hu)
    · intro u hu
      have he : Real.exp (2*T) ≤ Real.exp (2*u) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsum := add_nonneg (ha u hu) (hb u hu)
      have hu' : a u - b u / 2 ≤ a u + b u := by linarith [hb u hu]
      exact (mul_le_mul_of_nonneg_left hu' (mul_nonneg hc.le (Real.exp_pos _).le)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) hsum).trans (gh u hu))
  let e (s : ℝ) := (c/2) * Real.exp (2*s)
  let weight (s : ℝ) := Real.exp (e s)
  have dw (s : ℝ) : HasDerivAt weight (weight s * (c * Real.exp (2*s))) s := by
    have d2 : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2:ℝ)
    simpa [weight,e] using
      ((((d2.exp).const_mul (c/2)).exp).congr_deriv (by ring :
        Real.exp (c / 2 * Real.exp (2*s)) * (c / 2 * (Real.exp (2*s) * 2)) =
          Real.exp (c / 2 * Real.exp (2*s)) * (c * Real.exp (2*s))))
  let v (s : ℝ) := weight s * (a s - b s)
  let v' (s : ℝ) := weight s * (c * Real.exp (2*s)) * (a s-b s) + weight s * v₁' s
  have dv (s : ℝ) (hs : T ≤ s) : HasDerivAt v (v' s) s := (dw s).mul (d₁ s hs)
  have hmono : MonotoneOn v (Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun s hs => (dv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dv s (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    have hs' : T ≤ s := interior_subset hs
    have hbound := g₁ s hs'
    have hf : 0 ≤ c * Real.exp (2*s) := mul_nonneg hc.le (Real.exp_pos _).le
    have hpos : 0 ≤ c * Real.exp (2*s) * (a s-b s) + v₁' s := by
      linarith [mul_nonneg hf (ha s hs'), hbound]
    dsimp only [v']
    rw [mul_assoc, ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le hpos
  have hcomp := hmono (mem_Ici.mpr (le_refl T)) (mem_Ici.mpr ht) ht
  change weight T * (a T - b T) ≤ weight t * (a t - b t) at hcomp
  have hdiff : b t-a t ≤ (b T-a T) * Real.exp (e T-e t) := by
    rw [Real.exp_sub, ← mul_div_assoc]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [weight] at hcomp
    linarith only [hcomp]
  have heq : e T - e t = (c/2) * (Real.exp (2*T)-Real.exp (2*t)) := by dsimp [e]; ring
  rw [heq] at hdiff
  exact ⟨by linarith [hcone t ht], by linarith [hcone t ht, hdiff]⟩

open Matrix
open scoped MatrixOrder

private theorem psd_product_trace_nonneg {k : ℕ} {B H : Matrix (Fin k) (Fin k) ℝ}
    (hB : B.PosSemidef) (hH : H.PosSemidef) : 0 ≤ (H * B).trace := by
  obtain ⟨L, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same L).trace_nonneg

/-- The two fast terms in the directional derivative of the signed row
energy combine into an anticommutator without moving factors past each other. -/
theorem fast_directional_trace {k n : ℕ} (H : Matrix (Fin k) (Fin k) ℝ)
    (S J : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin k) (Fin n) ℝ)
    (hH : H.IsHermitian) (hS : S.IsHermitian) :
    ((H * Z * S) * J * Zᴴ + Z * J * (H * Z * S)ᴴ).trace =
      (H * (Z * (S * J + J * S) * Zᴴ)).trace := by
  simp only [Matrix.conjTranspose_mul, hH.eq, hS.eq, Matrix.mul_add,
    Matrix.add_mul, Matrix.trace_add]
  have hcyc : (Z * J * (S * (Zᴴ * H))).trace = (H * (Z * J * S * Zᴴ)).trace := by
    rw [Matrix.trace_mul_comm H]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.mul_assoc]

/-- Coercivity of the signed quadratic leading derivative, in rectangular
dimensions, with no commutation between the row and column weights. -/
theorem weighted_signed_trace {k n : ℕ} (Z : Matrix (Fin k) (Fin n) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (S J : Matrix (Fin n) (Fin n) ℝ)
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hH : H.PosSemidef)
    (hδ : (H - δ • 1).PosSemidef)
    (hgap : (S * J + J * S - γ • 1).PosSemidef) :
    (γ * δ) * (Z * Zᴴ).trace ≤
      (H * (Z * (S * J + J * S) * Zᴴ)).trace := by
  have h₁ := psd_product_trace_nonneg (hgap.mul_mul_conjTranspose_same Z) hH
  have h₂ := psd_product_trace_nonneg (posSemidef_self_mul_conjTranspose Z) hδ
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at h₁ h₂
  nlinarith only [h₁, mul_nonneg hγ h₂]

private theorem entry_mul_deriv {l m n : ℕ} {t : ℝ}
    {X : ℝ → Matrix (Fin l) (Fin m) ℝ} {Y : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {X' : Matrix (Fin l) (Fin m) ℝ} {Y' : Matrix (Fin m) (Fin n) ℝ}
    (hx : ∀ i j, HasDerivAt (fun u => X u i j) (X' i j) t)
    (hy : ∀ i j, HasDerivAt (fun u => Y u i j) (Y' i j) t) (i : Fin l) (j : Fin n) :
    HasDerivAt (fun u => (X u * Y u) i j) ((X' * Y t + X t * Y') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun z _ => (hx i z).mul (hy z j)

/-- Full derivative of the signed energy, with the derivative of the moving
splitting and the row-ODE residual both retained in their original order. -/
theorem signed_row_energy_deriv {k n : ℕ} {t : ℝ}
    (Z : ℝ → Matrix (Fin k) (Fin n) ℝ) (J : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (S J' : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin n) ℝ) (hH : H.IsHermitian) (hS : S.IsHermitian)
    (hz : ∀ i j, HasDerivAt (fun u => Z u i j) ((H * Z t * S + R) i j) t)
    (hj : ∀ i j, HasDerivAt (fun u => J u i j) (J' i j) t) :
    HasDerivAt (fun u => (Z u * J u * (Z u)ᴴ).trace)
      ((H * (Z t * (S * J t + J t * S) * (Z t)ᴴ)).trace +
       (R * J t * (Z t)ᴴ + Z t * J' * (Z t)ᴴ + Z t * J t * Rᴴ).trace) t := by
  have hzt (i : Fin n) (j : Fin k) :
      HasDerivAt (fun u => (Z u)ᴴ i j) ((H * Z t * S + R)ᴴ i j) t := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using hz j i
  have hp := entry_mul_deriv (X := Z) (Y := J) hz hj
  have hq := entry_mul_deriv (X := fun u => Z u * J u) (Y := fun u => (Z u)ᴴ) hp hzt
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hq i i)
  apply h.congr_deriv
  change (((H * Z t * S + R) * J t + Z t * J') * (Z t)ᴴ +
    Z t * J t * (H * Z t * S + R)ᴴ).trace = _
  rw [← fast_directional_trace H S (J t) (Z t) hH hS]
  simp only [Matrix.add_mul, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.trace_add]
  ring

end CodexCollapseFastTime

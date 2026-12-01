import HebbianGlobalBounds

/-!
# Real transverse blocks at arbitrary interior equilibria

The symmetric (T,N) sector has a real diagonalization throughout the
closed admissible timescale interval at its upper end. The construction
uses the strictly positive lower-left coefficient even when the upper-right
coefficient vanishes. The final shear removes the drive into the neutral
skew coordinates.
-/

namespace HebbianTransverseBlocks

open Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def beta (τ x y : ℝ) := (τ⁻¹-2)*(x⁻¹+y⁻¹)
def gamma (x y : ℝ) := 2*(x+y)
noncomputable def delta (τ x y : ℝ) := -(τ⁻¹+(τ⁻¹-2)*(x/y+y/x))
noncomputable def block (τ x y : ℝ) : Mat2 := !![-4, beta τ x y; gamma x y, delta τ x y]

/-- The lower-left entry remains positive at the endpoint, where the
two diagonal entries are -4 and -2. -/
theorem discriminant_pos {τ x y : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) :
    0 < ((-4:ℝ)-delta τ x y)^2 + 4 * beta τ x y * gamma x y := by
  rcases lt_or_eq_of_le ht' with h|h
  · have htInv : 2 < τ⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) ht]; linarith
    have hb : 0 < beta τ x y := mul_pos (sub_pos.mpr htInv) (add_pos (inv_pos.mpr hx) (inv_pos.mpr hy))
    have hg : 0 < gamma x y := mul_pos zero_lt_two (add_pos hx hy)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by norm_num) hb) hg)
  · subst τ; norm_num [delta,beta]

/-- Ordered distinct strictly negative real roots, with Viète data, for
the exact symmetric sector and no separation condition on the input pair. -/
theorem negative_distinct_roots {τ x y : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ lo hi : ℝ, lo < hi ∧ hi < 0 ∧
      lo+hi = -4+delta τ x y ∧ lo*hi = (-4)*delta τ x y - beta τ x y * gamma x y := by
  let disc := ((-4:ℝ)-delta τ x y)^2 + 4*beta τ x y*gamma x y
  have hdisc : 0 < disc := discriminant_pos ht ht' hx hy
  obtain ⟨htr,hdet⟩ := HebbianGlobalBounds.transverse_block_hurwitz ht ht' hx hy
  change (-4:ℝ) + delta τ x y < 0 at htr
  change 0 < (-4:ℝ)*delta τ x y - beta τ x y * gamma x y at hdet
  let lo := ((-4+delta τ x y)-Real.sqrt disc)/2
  let hi := ((-4+delta τ x y)+Real.sqrt disc)/2
  have hlt : lo < hi := by dsimp [lo,hi]; linarith [Real.sqrt_pos.2 hdisc]
  have hsum : lo+hi = -4 + delta τ x y := by dsimp [lo,hi]; ring
  have hprod : lo*hi = (-4)*delta τ x y - beta τ x y*gamma x y := by
    have hroot := Real.sq_sqrt hdisc.le
    dsimp only [disc] at hroot
    dsimp only [lo,hi,disc]
    nlinarith only [hroot]
  refine ⟨lo,hi,hlt,?_,hsum,hprod⟩
  by_contra! hnon
  have hlo : lo < 0 := by linarith
  linarith [mul_nonpos_of_nonpos_of_nonneg hlo.le hnon]

/-- A genuine similarity certificate. The same matrix of eigenvectors
works for unequal/equal selected inputs and also for τ=1/2. -/
theorem real_similarity {τ x y : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ lo hi : ℝ, lo < hi ∧ hi < 0 ∧ ∃ S : Mat2, IsUnit S.det ∧
      S⁻¹ * block τ x y * S = !![lo,0;0,hi] := by
  obtain ⟨lo,hi,hlt,hneg,hs,hp⟩ := negative_distinct_roots ht ht' hx hy
  let d := delta τ x y
  let b := beta τ x y
  let c := gamma x y
  let S : Mat2 := !![lo-d,hi-d;c,c]
  have hdet : S.det = c*(lo-hi) := by simp [S,Matrix.det_fin_two]; ring
  have hc : 0 < c := mul_pos zero_lt_two (add_pos hx hy)
  have hSu : IsUnit S.det := by rw [hdet]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hc.ne' (sub_ne_zero.mpr hlt.ne))
  have eq1 : (-4)*(lo-d) + b*c = lo*(lo-d) := by
    dsimp only [d,b,c]; nlinarith only [hp, congrArg (fun z : ℝ => z*lo) hs]
  have eq2 : (-4)*(hi-d) + b*c = hi*(hi-d) := by
    dsimp only [d,b,c]; nlinarith only [hp, congrArg (fun z : ℝ => z*hi) hs]
  have he : block τ x y * S = S * !![lo,0;0,hi] := by
    change (!![(-4:ℝ),b;c,d] : Mat2) * !![lo-d,hi-d;c,c] =
      !![lo-d,hi-d;c,c] * !![lo,0;0,hi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith only [eq1,eq2]
  refine ⟨lo,hi,hlt,hneg,S,hSu,?_⟩
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSu, Matrix.one_mul]

/-- The actual block is a unit, including when the two chosen input eigenvalues coincide. -/
theorem block_isUnit {τ x y : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) : IsUnit (block τ x y) := by
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply isUnit_iff_ne_zero.mpr
  obtain ⟨_,hdet⟩ := HebbianGlobalBounds.transverse_block_hurwitz ht ht' hx hy
  change 0 < (-4:ℝ)*delta τ x y - beta τ x y * gamma x y at hdet
  simpa [block, Matrix.det_fin_two] using hdet.ne'

/-- Linear equivalence for the real two-dimensional block, suitable for the neutral shear. -/
noncomputable def blockEquiv {τ x y : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (block τ x y).toLinearEquiv' (block_isUnit ht ht' hx hy).nonempty_invertible.some

theorem blockEquiv_apply {τ x y : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) (v : Fin 2 → ℝ) :
    blockEquiv ht ht' hx hy v = (block τ x y) *ᵥ v := rfl

/-- The already certified Hurwitz quadratic form is strictly dissipative
for the actual block on every nonzero trajectory state. -/
theorem block_metric_strict {τ x y t : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) {s w : ℝ → ℝ}
    (ds : HasDerivAt s (-4*s t + beta τ x y*w t) t)
    (dw : HasDerivAt w (gamma x y*s t + delta τ x y*w t) t)
    (hne : s t ≠ 0 ∨ w t ≠ 0) :
    let E := fun u => HebbianGlobalBounds.hurwitzLyap2 (-4) (beta τ x y)
      (gamma x y) (delta τ x y) (s u) (w u)
    0 < E t ∧ ∃ v : ℝ, v < 0 ∧ HasDerivAt E v t := by
  dsimp only
  obtain ⟨htr,hdet⟩ := HebbianGlobalBounds.transverse_block_hurwitz ht ht' hx hy
  have hsq : 0 < s t ^ 2 + w t ^ 2 := by
    rcases hne with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  exact ⟨HebbianGlobalBounds.hurwitzLyap2_pos hdet hne, _,
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two htr) hdet) hsq,
    HebbianGlobalBounds.hurwitzLyap2_deriv ds dw⟩

section Shear

variable {V C : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup C] [Module ℝ C]

/-- K - D L⁻¹ Y as an invertible change of variables. -/
def removeDrive (L : V ≃ₗ[ℝ] V) (D : V →ₗ[ℝ] C) : (C × V) ≃ₗ[ℝ] (C × V) where
  toFun z := (z.1 - D (L.symm z.2),z.2)
  invFun z := (z.1 + D (L.symm z.2),z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by simp; abel
  map_smul' r z := by simp [smul_sub]

/-- The shear conjugates the driven system to the direct sum of the zero
map on skew coordinates and the original invertible stable block. -/
theorem removeDrive_intertwines (L : V ≃ₗ[ℝ] V) (D : V →ₗ[ℝ] C) (z : C × V) :
    removeDrive L D (D z.2,L z.2) = (0,L ((removeDrive L D z).2)) := by
  simp [removeDrive]

end Shear

end HebbianTransverseBlocks

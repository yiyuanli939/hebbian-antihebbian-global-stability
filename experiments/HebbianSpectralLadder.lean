import HebbianIteratedFreezing

namespace HebbianSpectralLadder

open Matrix HebbianIteratedFreezing

variable {n : ℕ}

private noncomputable def liftD (U : unitary (Input n)) (d : Fin n → ℝ) : Input n :=
  Unitary.conjStarAlgAut ℝ _ U (diagonal d)

private theorem lift_one (U : unitary (Input n)) : liftD U 1 = 1 := by
  simp [liftD]

private theorem lift_sub (U : unitary (Input n)) (d e : Fin n → ℝ) :
    liftD U (d-e) = liftD U d - liftD U e := by
  have hd : diagonal (d-e) = diagonal d - diagonal e := (diagonalAddMonoidHom (Fin n) ℝ).map_sub d e
  simp only [liftD, hd, map_sub]
private theorem lift_add (U : unitary (Input n)) (d e : Fin n → ℝ) :
    liftD U (d+e) = liftD U d + liftD U e := by
  have hd : diagonal (d+e) = diagonal d + diagonal e := (diagonalAddMonoidHom (Fin n) ℝ).map_add d e
  simp only [liftD, hd, map_add]
private theorem lift_smul (U : unitary (Input n)) (a : ℝ) (d : Fin n → ℝ) :
    liftD U (a • d) = a • liftD U d := by simp [liftD, Matrix.diagonal_smul]
private theorem lift_mul (U : unitary (Input n)) (d e : Fin n → ℝ) :
    liftD U (d*e) = liftD U d * liftD U e := by
  simp only [liftD, ← map_mul, Matrix.diagonal_mul_diagonal']
  rfl
private theorem lift_psd (U : unitary (Input n)) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (liftD U d).PosSemidef := (Matrix.posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same _

noncomputable def indicator (d : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  fun i => if d i = μ then 1 else 0

private noncomputable def sector (U : unitary (Input n)) (d : Fin n → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hle : ∀ i, μ ≤ d i) : Sector (liftD U d) where
  μ := μ
  positive := hμ
  lower := by
    rw [← lift_one U, ← lift_smul, ← lift_sub]
    exact lift_psd _ _ (fun i => by simpa using sub_nonneg.mpr (hle i))
  P := liftD U (indicator d μ)
  symm := (Matrix.isHermitian_iff_isSymm.mp (lift_psd U (indicator d μ)
    (fun i => by simp [indicator]; split <;> norm_num)).isHermitian).eq
  idem := by
    rw [← lift_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply, indicator]
    split <;> norm_num
  eigen := by
    have he : liftD U d * liftD U (indicator d μ) = μ • liftD U (indicator d μ) := by
      rw [← lift_mul, ← lift_smul]
      congr 1
      funext i
      by_cases h : d i = μ <;> simp [indicator,h]
    intro j
    exact congrArg (fun N : Input n => N.col j) he
  fixes := by
    intro v hv
    let g : Fin n → ℝ := fun i => (d i - μ)⁻¹
    have hm : g * (d - μ • 1) = 1 - indicator d μ := by
      funext i
      by_cases h : d i = μ <;> simp [g, indicator, h, sub_ne_zero.mpr]
    have he := congrArg (liftD U) hm
    rw [lift_mul, lift_sub, lift_smul, lift_one, lift_sub, lift_one] at he
    have hv' := congrArg (fun N : Input n => N *ᵥ v) he
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hv, sub_self, Matrix.mulVec_zero] at hv'
    exact (sub_eq_zero.mp hv'.symm).symm

noncomputable def levels (d : Fin n → ℝ) := Finset.univ.image d

/-- Replacing every occurrence of μ by an existing distinct ν removes exactly μ from
the set of diagonal eigenvalues, independently of its multiplicity. -/
theorem levels_raise (d : Fin n → ℝ) {μ ν : ℝ} (hne : ν ≠ μ)
    (hν : ν ∈ levels d) :
    levels (d + (ν-μ) • indicator d μ) = (levels d).erase μ := by
  classical
  ext x
  simp only [levels, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : d i = μ
    · simpa [indicator,h,hne] using (show ν ≠ μ ∧ ∃ j, d j = ν from
        ⟨hne, by simpa [levels] using hν⟩)
    · simp [indicator,h]
  · rintro ⟨hx,i,rfl⟩
    exact ⟨i,by simp [indicator,hx]⟩

private theorem ladder_diagonal (U : unitary (Input n)) (hn : 0 < n)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) : Nonempty (Ladder n (liftD U d)) := by
  classical
  have hne : (levels d).Nonempty := ⟨d ⟨0,hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let μ := (levels d).min' hne
  have hm : μ ∈ levels d := Finset.min'_mem _ _
  obtain ⟨iμ,_,him⟩ := Finset.mem_image.mp hm
  have hlo (i : Fin n) : μ ≤ d i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hμ : 0 < μ := him ▸ hd iμ
  let S := sector U d μ hμ hlo
  by_cases hall : ∀ i, d i = μ
  · refine ⟨Ladder.terminal S ?_⟩
    change liftD U (indicator d μ) = 1
    have hi : indicator d μ = 1 := by funext i; simp [indicator, hall]
    rw [hi,lift_one]
  · push Not at hall
    obtain ⟨j,hj⟩ := hall
    have hn' : ((levels d).erase μ).Nonempty :=
      ⟨d j, Finset.mem_erase.mpr ⟨hj, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    let ν := ((levels d).erase μ).min' hn'
    have hv : ν ∈ (levels d).erase μ := Finset.min'_mem _ _
    obtain ⟨hdiff,hmem⟩ := Finset.mem_erase.mp hv
    obtain ⟨iν,_,hiν⟩ := Finset.mem_image.mp hmem
    have hlt : μ < ν := lt_of_le_of_ne (hiν ▸ hlo iν) hdiff.symm
    let e := d + (ν-μ) • indicator d μ
    have he (i : Fin n) : 0 < e i := by
      by_cases hh : d i = μ <;> simp [e,indicator,hh] <;> linarith [hd i]
    have hcard : (levels e).card < (levels d).card := by
      rw [show levels e = (levels d).erase μ from levels_raise d hdiff hmem]
      exact Finset.card_erase_lt_of_mem hm
    obtain ⟨rest⟩ := ladder_diagonal U hn e he
    refine ⟨Ladder.raise S (ν-μ) (sub_pos.mpr hlt) ?_⟩
    change Ladder n (liftD U d + (ν-μ) • liftD U (indicator d μ))
    simpa only [e, lift_add, lift_smul] using rest
termination_by (levels d).card

/-- Every nonempty finite-dimensional real SPD input admits the dimension-preserving
sector ladder, with no simple-spectrum hypothesis. -/
theorem exists_ladder {A : Input n} (hn : 0 < n) (hA : A.PosDef) : Nonempty (Ladder n A) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  have he : A = liftD U d := by
    simpa only [liftD, U, d, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hA.isHermitian.spectral_theorem
  rw [he]
  exact ladder_diagonal U hn d hA.eigenvalues_pos

end HebbianSpectralLadder

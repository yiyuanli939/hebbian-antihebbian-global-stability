import HebbianSpectralLadder

namespace HebbianSpectralRounding

open Matrix HebbianSpectralLadder
open scoped BigOperators

variable {n : ℕ}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def pinch (d : Fin n → ℝ) (T : Sq n) : Sq n :=
  of fun i j => if d i = d j then T i j else 0

/-- In the diagonalizing basis the pinching retains exactly the equal-eigenvalue entries. -/
theorem pinch_eq_sum (d : Fin n → ℝ) (T : Sq n) :
    pinch d T = ∑ μ ∈ levels d, diagonal (indicator d μ) * T * diagonal (indicator d μ) := by
  classical
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (d i)]
  · simp only [pinch, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, indicator]
    by_cases h : d i = d j
    · simp [h]
    · simp [h,Ne.symm h]
  · intro b _ hb
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, indicator, Ne.symm hb]
  · intro h
    exact (h (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim

theorem commutator_entry (d : Fin n → ℝ) (T : Sq n) (i j : Fin n) :
    (diagonal d * T - T * diagonal d) i j = (d i - d j) * T i j := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem pinch_commutes (d : Fin n → ℝ) (T : Sq n) :
    diagonal d * pinch d T = pinch d T * diagonal d := by
  ext i j
  by_cases h : d i = d j <;> simp [pinch, Matrix.diagonal_mul, Matrix.mul_diagonal,h,mul_comm]

/-- Uniform gap estimate, including the case of a single distinct input eigenvalue. -/
theorem entry_gap_bound (d : Fin n → ℝ) (T : Sq n) {γ : ℝ}
    (hg : ∀ i j, d i ≠ d j → γ ≤ |d i - d j|) (i j : Fin n) :
    γ * |(T - pinch d T) i j| ≤ |(diagonal d * T - T * diagonal d) i j| := by
  rw [commutator_entry, abs_mul]
  by_cases h : d i = d j
  · simp [pinch,h]
  · simpa only [Matrix.sub_apply,pinch,Matrix.of_apply,if_neg h,sub_zero] using
      mul_le_mul_of_nonneg_right (hg i j h) (abs_nonneg (T i j))

/-- Finite spectra admit a positive cross-sector gap. Adjoining the number one
also covers empty and single-level spectra without a separate case. -/
theorem exists_gap (d : Fin n → ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ i j, d i ≠ d j → γ ≤ |d i - d j| := by
  classical
  let D := ((Finset.univ : Finset (Fin n × Fin n)).image (fun p => |d p.1 - d p.2|)).erase 0
  let E := insert (1 : ℝ) D
  have hn : E.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨E.min' hn, ?_, ?_⟩
  · obtain he := Finset.min'_mem E hn
    rcases Finset.mem_insert.mp he with he | he
    · rw [he]; norm_num
    · obtain ⟨h0,hm⟩ := Finset.mem_erase.mp he
      obtain ⟨p,_,eq⟩ := Finset.mem_image.mp hm
      rw [← eq] at h0 ⊢
      exact lt_of_le_of_ne (abs_nonneg _) h0.symm
  · intro i j hij
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_erase.mpr ⟨abs_ne_zero.mpr (sub_ne_zero.mpr hij),
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩

/-- The same bound in squared Frobenius norm, with the sharp gap factor γ². -/
theorem frobenius_sq_gap (d : Fin n → ℝ) (T : Sq n) {γ : ℝ} (hγ : 0 < γ)
    (hg : ∀ i j, d i ≠ d j → γ ≤ |d i - d j|) :
    γ^2 * (∑ i, ∑ j, ((T-pinch d T) i j)^2) ≤
      ∑ i, ∑ j, ((diagonal d*T-T*diagonal d) i j)^2 := by
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := entry_gap_bound d T hg i j
  have hs := pow_le_pow_left₀ (mul_nonneg hγ.le (abs_nonneg _)) h 2
  simpa only [mul_pow, sq_abs] using hs

open scoped Matrix.Norms.Frobenius in
private theorem norm_square (T : Sq n) : ‖T‖^2 = ∑ i, ∑ j, (T i j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

open scoped Matrix.Norms.Frobenius in
/-- For a fixed diagonal spectrum the same positive gap controls the ordinary Frobenius
norm for every matrix, even in the presence of repeated eigenvalues. -/
theorem frobenius_bound (d : Fin n → ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ T : Sq n, γ * ‖T - pinch d T‖ ≤ ‖diagonal d*T-T*diagonal d‖ := by
  obtain ⟨γ,hγ,hg⟩ := exists_gap d
  refine ⟨γ,hγ,fun T => ?_⟩
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _)
  rw [mul_pow, norm_square, norm_square]
  exact frobenius_sq_gap d T hγ hg

/-- For orthogonal projections P,T the compressed idempotency error is an exact Gram matrix. -/
theorem block_defect (P T : Sq n) (hp : Pᵀ = P) (hi : P*P=P) (ht : Tᵀ=T) (hh : T*T=T) :
    P*T*P - (P*T*P)*(P*T*P) = ((1-P)*T*P)ᵀ * ((1-P)*T*P) := by
  have he : (1-P)*(1-P) = 1-P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hi]; abel
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hp, ht]
  calc P*T*P - (P*T*P)*(P*T*P)
      = P*T*(1-P)*T*P := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            Matrix.mul_assoc, ← Matrix.mul_assoc P P, hi, hh]
    _ = (P*(T*(1-P)))*((1-P)*T*P) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (1-P) (1-P), he]

/-- Scalar thresholding has an error controlled by the idempotency defect, with
no prior spectral separation assumption. -/
theorem scalar_round_bound (x : ℝ) :
    |(if 1/2 < x then 1 else 0) - x| ≤ 2 * |x-x^2| := by
  have he : x-x^2 = x*(1-x) := by ring
  rw [he,abs_mul]
  by_cases hx : 1/2 < x
  · rw [if_pos hx]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 1 ≤ 2*|x| by linarith [le_abs_self x]) (abs_nonneg (1-x))]
  · rw [if_neg hx,zero_sub,abs_neg]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ 2*|1-x| by linarith [le_abs_self (1-x), le_of_not_gt hx]) (abs_nonneg x)]

/-- Thresholding the spectrum of a symmetric matrix at 1/2 constructs a commuting
orthogonal projector with squared Frobenius error at most four times the squared
idempotency defect. The formula uses ordinary traces of symmetric matrix squares. -/
theorem exists_round_projection_commutant (H : Sq n) (hs : H.IsHermitian) :
    ∃ J : Sq n, Jᵀ = J ∧ J*J = J ∧ (∀ A : Sq n, A*H=H*A → A*J=J*A) ∧
      ((J-H)*(J-H)).trace ≤ 4 * ((H-H*H)*(H-H*H)).trace := by
  let d := hs.eigenvalues
  let q : Fin n → ℝ := fun i => if 1/2 < d i then 1 else 0
  let U := hs.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℝ _ U
  let D : Sq n := diagonal d
  let E : Sq n := diagonal q
  have hH : H = L D := by
    simpa only [L,U,D,d,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hs.spectral_theorem
  have htr (Z : Sq n) : (L Z).trace = Z.trace := by
    simp only [L,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul]
  have hq (i : Fin n) : q i * q i = q i := by simp only [q]; split <;> norm_num
  have hE : E*E=E := by
    simp only [E,Matrix.diagonal_mul_diagonal,hq]
  have hpos : E.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr
    (fun i => by dsimp [q]; split <;> norm_num)
  refine ⟨L E,(Matrix.isHermitian_iff_isSymm.mp (hpos.mul_mul_conjTranspose_same (U : Sq n)).isHermitian).eq,
    ?_, ?_, ?_⟩
  · rw [← map_mul,hE]
  · intro A ha
    let B := L.symm A
    have hAB : L B = A := L.apply_symm_apply A
    have hBD : B*D = D*B := by
      apply L.injective
      change L (B*D) = L (D*B)
      rw [map_mul,map_mul,hAB,← hH]
      exact ha
    have hBE : B*E = E*B := by
      ext i j
      have hc := congrArg (fun Z : Sq n => Z i j) hBD
      change (B * diagonal d) i j = (diagonal d * B) i j at hc
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
      change (B * diagonal q) i j = (diagonal q * B) i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hd : d i = d j
      · have hqij : q i = q j := by simp only [q,hd]
        rw [hqij,mul_comm]
      · have he : (d i - d j) * B i j = 0 := by linarith only [hc]
        rw [(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd),zero_mul,mul_zero]
    calc
      A*(L E) = L (B*E) := by rw [map_mul,hAB]
      _ = L (E*B) := congrArg L hBE
      _ = (L E)*A := by rw [map_mul,hAB]
  · rw [hH,← map_mul L D D,← map_sub,← map_sub,← map_mul,← map_mul,htr,htr]
    simp only [D,E,Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he := scalar_round_bound (d i)
    change |q i - d i| ≤ 2 * |d i - (d i)^2| at he
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    simp only [mul_pow, sq_abs] at hh
    nlinarith only [hh]

/-- The earlier one-matrix specialization. -/
theorem exists_round_projection (H : Sq n) (hs : H.IsHermitian) :
    ∃ J : Sq n, Jᵀ = J ∧ J*J = J ∧ H*J = J*H ∧
      ((J-H)*(J-H)).trace ≤ 4 * ((H-H*H)*(H-H*H)).trace := by
  obtain ⟨J,hsJ,hiJ,hc,he⟩ := exists_round_projection_commutant H hs
  exact ⟨J,hsJ,hiJ,hc H rfl,he⟩

theorem pinch_symmetric (d : Fin n → ℝ) (T : Sq n) (hT : Tᵀ = T) :
    (pinch d T)ᵀ = pinch d T := by
  ext i j
  have ht := congrArg (fun Z : Sq n => Z i j) hT
  change T j i = T i j at ht
  by_cases h : d i = d j <;> simp [pinch,Matrix.transpose_apply,h,ht,eq_comm]

/-- Apply spectral thresholding to the full pinched matrix at once. The exact projector
commutes with the original diagonal covariance, including when different blocks have
coincident pinched eigenvalues. -/
theorem exists_pinch_round_projection (d : Fin n → ℝ) (T : Sq n) (hT : Tᵀ = T) :
    let H := pinch d T
    ∃ J : Sq n, Jᵀ = J ∧ J*J = J ∧ (diagonal d)*J = J*(diagonal d) ∧
      ((J-H)*(J-H)).trace ≤ 4 * ((H-H*H)*(H-H*H)).trace := by
  have hs : (pinch d T).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (pinch_symmetric d T hT)
  obtain ⟨J,hsJ,hiJ,hc,he⟩ := exists_round_projection_commutant (pinch d T) hs
  exact ⟨J,hsJ,hiJ,hc (diagonal d) (pinch_commutes d T),he⟩

end HebbianSpectralRounding

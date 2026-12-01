import HebbianEnergyTaylor
import HebbianFrameCorrection
import HebbianCone

/-! Uniform quadratic dissipation on compact positive-definite feedback sets. -/
namespace HebbianCompactDissipation

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability HebbianQuarticLyapunov
open scoped Matrix.Norms.Frobenius

abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
abbrev Rect (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ
abbrev Vel (k n : ℕ) := Rect k n × Sq k

variable {k n : ℕ}

private noncomputable def core (τ : ℝ) (M : Sq k) (z : Vel k n) : ℝ :=
  (1/2:ℝ)*‖M*z.1‖^2+(τ/2)*(z.2*M*z.2*M).trace

private theorem core_pos {τ : ℝ} (hτ : 0 < τ) {M : Sq k} (hM : M.PosDef)
    {z : Vel k n} (hs : z.2ᵀ=z.2) (hz : z ≠ 0) : 0 < core τ M z := by
  have hq := trace_symm_mul_posDef_sq_nonneg hM hs
  have hp := sq_nonneg ‖M*z.1‖
  by_contra! h
  dsimp [core] at h
  have hp0 : ‖M*z.1‖^2=0 := by nlinarith only [h,hp,mul_nonneg hτ.le hq]
  have hq0 : (z.2*M*z.2*M).trace=0 := by
    by_contra! hh
    nlinarith only [h,hp,mul_pos hτ (lt_of_le_of_ne hq hh.symm)]
  have hP : M*z.1=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)
  have hh := congrArg (fun Y : Rect k n => M⁻¹*Y) hP
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),
    Matrix.one_mul, Matrix.mul_zero] at hh
  exact hz (Prod.ext hh ((trace_symm_mul_posDef_sq_eq_zero_iff hM hs).mp hq0))

private theorem core_smul (τ : ℝ) (M : Sq k) (a : ℝ) (z : Vel k n) :
    core τ M (a • z) = a^2*core τ M z := by
  simp only [core,Prod.smul_fst,Prod.smul_snd,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- Compactness on normalized symmetric velocities gives a common coercivity
constant, valid also in the zero-dimensional cases. -/
theorem compact_core (n : ℕ) {τ : ℝ} (hτ : 0 < τ) {K : Set (Sq k)}
    (hK : IsCompact K) (hpd : ∀ M ∈ K, M.PosDef) :
    ∃ c > 0, ∀ M ∈ K, ∀ P : Rect k n, ∀ Q : Sq k, Qᵀ=Q →
      c*(‖P‖+‖Q‖)^2 ≤ (1/2:ℝ)*‖M*P‖^2+(τ/2)*(Q*M*Q*M).trace := by
  let S := Metric.sphere (0 : Vel k n) 1 ∩ {z : Vel k n | z.2ᵀ=z.2}
  let f := fun p : Sq k × Vel k n => core τ p.1 p.2
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq continuous_snd.matrix_transpose continuous_snd)
  have hcont : Continuous f := by
    have hm : Continuous (fun p : Sq k × Vel k n => p.1) := continuous_fst
    have hw : Continuous (fun p : Sq k × Vel k n => p.2.1) := continuous_snd.fst
    have hq : Continuous (fun p : Sq k × Vel k n => p.2.2) := continuous_snd.snd
    exact (continuous_const.mul ((hm.matrix_mul hw).norm.pow 2)).add
      (continuous_const.mul ((((hq.matrix_mul hm).matrix_mul hq).matrix_mul hm).matrix_trace))
  have hex : ∃ c > 0, ∀ p ∈ K ×ˢ S, c ≤ f p := by
    rcases (K ×ˢ S).eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨p,hp,hmin⟩ := (hK.prod hS).exists_isMinOn h hcont.continuousOn
    refine ⟨f p,core_pos hτ (hpd p.1 hp.1) hp.2.2 (fun hz => ?_),hmin⟩
    have hh : dist p.2 0=1 := hp.2.1
    simp [hz] at hh
  obtain ⟨c,hc,hc'⟩ := hex
  refine ⟨c/4,by positivity,?_⟩
  intro M hM P Q hs
  let z : Vel k n := (P,Q)
  by_cases hz : z = 0
  · have hP : P=0 := congrArg Prod.fst hz
    have hQ : Q=0 := congrArg Prod.snd hz
    simp [hP,hQ]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let v := ‖z‖⁻¹ • z
  have hv : v ∈ S := by
    refine ⟨?_,?_⟩
    · change dist (‖z‖⁻¹ • z) 0 = 1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · change (‖z‖⁻¹ • Q)ᵀ = ‖z‖⁻¹ • Q
      rw [transpose_smul,hs]
  have hl := hc' (M,v) ⟨hM,hv⟩
  change c ≤ core τ M v at hl
  have hvz : ‖z‖ • v = z := smul_inv_smul₀ hpos.ne' z
  have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg ‖z‖)
  rw [← core_smul,hvz] at hh
  have hnorm : ‖P‖+‖Q‖ ≤ 2*‖z‖ := by
    have h1 := norm_fst_le z
    have h2 := norm_snd_le z
    change ‖P‖ ≤ ‖z‖ at h1
    change ‖Q‖ ≤ ‖z‖ at h2
    linarith
  change c/4*(‖P‖+‖Q‖)^2 ≤ core τ M z
  have hsq := pow_le_pow_left₀ (add_nonneg (norm_nonneg P) (norm_nonneg Q)) hnorm 2
  nlinarith only [hh,mul_le_mul_of_nonneg_left hsq hc.le]

private theorem frob_eq_norm (X : Rect k n) : frobSq X = ‖X‖^2 :=
  (HebbianFrameCorrection.norm_sq_eq_trace X).symm

private theorem velocity_symmetric {τ : ℝ} {A : Sq n} (hA : A.PosDef)
    {M : Sq k} (hM : M.PosDef) (W : Rect k n) : (rhsM τ A W M)ᵀ=rhsM τ A W M := by
  have ha := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hm := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  simp only [rhsM,transpose_smul,transpose_sub,transpose_mul,transpose_nonsing_inv,
    hm,ha,transpose_transpose,Matrix.mul_assoc]

private theorem endpoint_defect_derivative {A : Sq n} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution (1/2) A W M) {t : ℝ} (ht : 0 ≤ t) :
    let D (u : ℝ) := Matrix.of (W u)*(Matrix.of (W u))ᵀ - Matrix.of (M u)*Matrix.of (M u)
    HasDerivWithinAt (fun u => frobSq (D u)) (-8*frobSq (D t)) (Ici 0) t := by
  intro D
  have hf (u : ℝ) (hu : 0 ≤ u) : Real.exp (4*u) • D u=D 0 := by
    simpa only [D,HebbianCone.defect,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using
      HebbianCone.half_defect_exact hA sol hu
  have he (u : ℝ) (hu : 0 ≤ u) : frobSq (D u)=Real.exp (-8*u)*frobSq (D 0) := by
    have hDu : D u=Real.exp (-(4*u)) • D 0 := by
      rw [← hf u hu,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]
    have he' : Real.exp (-(4*u))^2=Real.exp (-8*u) := by
      rw [sq,← Real.exp_add]; congr 1; ring
    rw [hDu,frob_eq_norm,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      he',frob_eq_norm]
  have hd := ((((hasDerivAt_id t).const_mul (-8:ℝ)).exp).mul_const (frobSq (D 0))).hasDerivWithinAt (s:=Ici 0)
  apply (hd.congr (fun u hu => he u hu) (he t ht)).congr_deriv
  rw [he t ht]
  simp only [id_eq]
  ring

private theorem cross_bound {K : Set (Sq k)} (hK : IsCompact K) :
    ∃ B ≥ 0, ∀ M ∈ K, ∀ Q D : Sq k,
      (1/2:ℝ)*((Q*M+M*Q)*D).trace ≤ B*‖Q‖*‖D‖ := by
  obtain ⟨L,hL⟩ := hK.isBounded.exists_norm_le
  let T : Sq k →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin k) ℝ ℝ).toContinuousLinearMap
  obtain ⟨N,hN,hT⟩ := T.bound
  refine ⟨N*(max L 0),by positivity,?_⟩
  intro M hM Q D
  have hMb : ‖M‖ ≤ max L 0 := (hL M hM).trans (le_max_left _ _)
  have hqm : ‖Q*M+M*Q‖ ≤ 2*(max L 0)*‖Q‖ := by
    have hh := (norm_add_le (Q*M) (M*Q)).trans
      (add_le_add (Matrix.frobenius_norm_mul Q M) (Matrix.frobenius_norm_mul M Q))
    nlinarith only [hh,mul_le_mul_of_nonneg_right hMb (norm_nonneg Q)]
  have h1 := (Matrix.frobenius_norm_mul (Q*M+M*Q) D).trans
    (mul_le_mul_of_nonneg_right hqm (norm_nonneg D))
  have h2 := (hT ((Q*M+M*Q)*D)).trans (mul_le_mul_of_nonneg_left h1 hN.le)
  change |((Q*M+M*Q)*D).trace| ≤ _ at h2
  linarith only [h2,le_abs_self (((Q*M+M*Q)*D).trace)]

private theorem young (c B q d : ℝ) (hc : 0 < c) :
    B*q*d ≤ (c/2)*q^2+(B^2/(2*c))*d^2 := by
  field_simp
  nlinarith only [sq_nonneg (c*q-B*d)]

/-- A fixed compact positive feedback set admits a polynomial weight and
a common dissipation constant for every physical solution. At the endpoint
the compact-set-dependent weight absorbs the mixed defect term. -/
theorem strong_dissipation {A : Sq n} (hA : A.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {K : Set (Sq k)}
    (hK : IsCompact K) (hp : ∀ M ∈ K, M.PosDef) :
    ∃ a > 0, ∃ c > 0,
      ∀ {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ},
      IsSolution τ A W M → ∀ {t : ℝ}, 0 < t → Matrix.of (M t) ∈ K →
      ∃ d, HasDerivAt (fun u => HebbianEnergyTaylor.energy a A (Matrix.of (W u),Matrix.of (M u))) d t ∧
        c*(‖rhsW A (Matrix.of (W t)) (Matrix.of (M t))‖+
          ‖rhsM τ A (Matrix.of (W t)) (Matrix.of (M t))‖)^2 ≤ d := by
  obtain ⟨c,hc,hcore⟩ := compact_core n hτ hK hp
  rcases lt_or_eq_of_le hhalf with hlt | heq
  · have hb : 0 < 1-2*τ := by linarith
    refine ⟨1/(4*(1-2*τ)),by positivity,c,hc,?_⟩
    intro W M sol t ht hM
    let Wt := Matrix.of (W t)
    let Mt := Matrix.of (M t)
    let P := rhsW A Wt Mt
    let Q := rhsM τ A Wt Mt
    let D := Wt*Wtᵀ-Mt*Mt
    have hd := (V_tau_hasDerivWithinAt hτ hlt hA sol ht.le).hasDerivAt (Ici_mem_nhds ht)
    refine ⟨_,hd,?_⟩
    have hh := hcore Mt hM P Q (velocity_symmetric hA (hp Mt hM) Wt)
    change c*(‖P‖+‖Q‖)^2 ≤ (1/2:ℝ)*frobSq (Mt*P) + (τ/2)*(Q*Mt*Q*Mt).trace + (2/(1-2*τ))*frobSq D
    rw [frob_eq_norm (Mt*P)]
    linarith only [hh,mul_nonneg (show 0 ≤ 2/(1-2*τ) by positivity) (frobSq_nonneg D)]
  · subst τ
    obtain ⟨B,_,hB⟩ := cross_bound hK
    let a := (1+B^2/(2*c))/8
    refine ⟨a,by dsimp [a]; positivity,c/2,by positivity,?_⟩
    intro W M sol t ht hM
    let Wt := Matrix.of (W t)
    let Mt := Matrix.of (M t)
    let P := rhsW A Wt Mt
    let Q := rhsM (1/2) A Wt Mt
    let D := Wt*Wtᵀ-Mt*Mt
    have hd := (W2_hasDerivWithinAt hτ hA sol ht.le).sub
      ((endpoint_defect_derivative hA sol ht.le).const_mul a)
    refine ⟨_,hd.hasDerivAt (Ici_mem_nhds ht),?_⟩
    change c/2*(‖P‖+‖Q‖)^2 ≤ (1/2:ℝ)*frobSq (Mt*P) +
      ((1/2)/2)*(Q*Mt*Q*Mt).trace - (1/2:ℝ)*((Q*Mt+Mt*Q)*D).trace - a*(-8*frobSq D)
    rw [frob_eq_norm (Mt*P),frob_eq_norm D]
    have hh := hcore Mt hM P Q (velocity_symmetric hA (hp Mt hM) Wt)
    have hb := hB Mt hM Q D
    have hy := young c B ‖Q‖ ‖D‖ hc
    have hs := pow_le_pow_left₀ (norm_nonneg Q)
      (show ‖Q‖ ≤ ‖P‖+‖Q‖ by linarith [norm_nonneg P]) 2
    dsimp only [a]
    nlinarith only [hh,hb,hy,mul_le_mul_of_nonneg_left hs hc.le,sq_nonneg ‖D‖]

/-- The same estimate for the phase-space product norm. -/
theorem strong_dissipation_state {A : Sq n} (hA : A.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {K : Set (Sq k)}
    (hK : IsCompact K) (hp : ∀ M ∈ K, M.PosDef) :
    ∃ a > 0, ∃ c > 0,
      ∀ {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ},
      IsSolution τ A W M → ∀ {t : ℝ}, 0 < t → Matrix.of (M t) ∈ K →
      ∃ d, HasDerivAt (fun u => HebbianEnergyTaylor.energy a A (Matrix.of (W u),Matrix.of (M u))) d t ∧
        c*‖(rhsW A (Matrix.of (W t)) (Matrix.of (M t)),
          rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)))‖^2 ≤ d := by
  obtain ⟨a,ha,c,hc,H⟩ := strong_dissipation hA hτ hhalf hK hp
  refine ⟨a,ha,c,hc,?_⟩
  intro W M sol t ht hM
  obtain ⟨d,hd,hs⟩ := H sol ht hM
  refine ⟨d,hd,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hc.le).trans hs⟩
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

#print axioms strong_dissipation_state
#print axioms compact_core
#print axioms strong_dissipation

end HebbianCompactDissipation

import HebbianQuarticLyapunov
import hebbian_lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Quadratic energy error at an equilibrium. All matrix estimates below use
the product of Frobenius-norm matrix spaces, including the rectangular block. -/
namespace HebbianEnergyTaylor

open Matrix Set
open scoped Matrix.Norms.Frobenius

/-- A single quadratic remainder constant suffices on a whole compact convex
set for every stationary center in that set. -/
theorem compact_stationary_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (s : Set E) (hs : IsCompact s) (hc : Convex ℝ s) :
    ∃ C > 0, ∀ x ∈ s, ∀ y ∈ s, fderiv ℝ f y=0 → |f x-f y| ≤ C*‖x-y‖^2 := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨L,hL⟩ := hdf.contDiffOn.exists_lipschitzOnWith (by norm_num) hc hs
  refine ⟨(L:ℝ)+1,by positivity,?_⟩
  intro x hx y hy hzero
  have hseg : segment ℝ y x ⊆ s := hc.segment_subset hy hx
  have hbound (z : E) (hz : z ∈ segment ℝ y x) :
      ‖fderiv ℝ f z‖ ≤ L*‖x-y‖ := by
    have h := hL.dist_le_mul z (hseg hz) y hy
    have hz' := segment_subset_closedBall_left y x hz
    change dist z y ≤ dist y x at hz'
    rw [dist_comm y x] at hz'
    rw [hzero,dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left (dist_eq_norm x y ▸ hz') L.coe_nonneg)
  have h := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => (hf.differentiable (by norm_num)).differentiableAt (x := u)) hbound
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  change |f x-f y| ≤ (L:ℝ)*‖x-y‖*‖x-y‖ at h
  nlinarith only [h,sq_nonneg ‖x-y‖]

abbrev State (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ × Matrix (Fin k) (Fin k) ℝ

noncomputable def energy {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : State k n) : ℝ :=
  HebbianQuarticLyapunov.W2 A x.1 x.2 -
    a * HebbianQuarticLyapunov.frobSq (x.1*x.1ᵀ-x.2*x.2)

private noncomputable def entry {k n : ℕ} (i : Fin k) (j : Fin n) :
    Matrix (Fin k) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => X i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem smooth_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {F : E → Matrix (Fin a) (Fin b) ℝ} {G : E → Matrix (Fin b) (Fin c) ℝ}
    (hf : ∀ i j, ContDiff ℝ 2 (fun x => F x i j)) (hg : ∀ i j, ContDiff ℝ 2 (fun x => G x i j))
    (i : Fin a) (j : Fin c) : ContDiff ℝ 2 (fun x => (F x*G x) i j) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun z _ => (hf _ z).mul (hg z _)

private theorem smooth_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {F : E → Matrix (Fin k) (Fin k) ℝ}
    (hf : ∀ i j, ContDiff ℝ 2 (fun x => F x i j)) : ContDiff ℝ 2 (fun x => (F x).trace) :=
  ContDiff.sum fun i _ => hf i i

theorem smooth_energy {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 2 (energy (k:=k) a A) := by
  have hw (i : Fin k) (j : Fin n) : ContDiff ℝ 2 (fun x : State k n => x.1 i j) :=
    (entry i j).contDiff.comp contDiff_fst
  have hm (i j : Fin k) : ContDiff ℝ 2 (fun x : State k n => x.2 i j) :=
    (entry i j).contDiff.comp contDiff_snd
  have ht (i : Fin n) (j : Fin k) : ContDiff ℝ 2 (fun x : State k n => x.1ᵀ i j) := hw j i
  have ha (i j : Fin n) : ContDiff ℝ 2 (fun _ : State k n => A i j) := contDiff_const
  have h₂ := smooth_product hm hm
  have h₄ := smooth_product (smooth_product h₂ hm) hm
  have h₁ := smooth_product (smooth_product (smooth_product hm hw) ha) ht
  have hW := smooth_product (smooth_product h₂ hw) ht
  have hD (i j : Fin k) : ContDiff ℝ 2 (fun x : State k n => (x.1*x.1ᵀ-x.2*x.2) i j) :=
    (smooth_product hw ht i j).sub (h₂ i j)
  exact (((contDiff_const.mul (smooth_trace h₁)).sub
    (contDiff_const.mul (smooth_trace hW))).add (contDiff_const.mul (smooth_trace h₄))).sub
      (contDiff_const.mul (smooth_trace (smooth_product hD (fun i j => hD j i))))

private structure Jet {k n : ℕ} (f : ℝ → Matrix (Fin k) (Fin n) ℝ)
    (X D : Matrix (Fin k) (Fin n) ℝ) : Prop where
  value : f 0=X
  diff : ∀ i j, HasDerivAt (fun t => f t i j) (D i j) 0

private theorem Jet.mul {k n m : ℕ} {f : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {g : ℝ → Matrix (Fin n) (Fin m) ℝ} {X P : Matrix (Fin k) (Fin n) ℝ}
    {Y Q : Matrix (Fin n) (Fin m) ℝ} (hf : Jet f X P) (hg : Jet g Y Q) :
    Jet (fun t => f t*g t) (X*Y) (P*Y+X*Q) := by
  refine ⟨by rw [hf.value,hg.value],?_⟩
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro l _
  rw [← hf.value,← hg.value]
  exact (hf.diff i l).mul (hg.diff l j)

private theorem Jet.sub {k n : ℕ} {f g : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {X P Y Q : Matrix (Fin k) (Fin n) ℝ} (hf : Jet f X P) (hg : Jet g Y Q) :
    Jet (fun t => f t-g t) (X-Y) (P-Q) :=
  ⟨by rw [hf.value,hg.value],fun i j => (hf.diff i j).sub (hg.diff i j)⟩

private theorem Jet.transpose {k n : ℕ} {f : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {X P : Matrix (Fin k) (Fin n) ℝ} (hf : Jet f X P) : Jet (fun t => (f t)ᵀ) Xᵀ Pᵀ :=
  ⟨by rw [hf.value],fun i j => hf.diff j i⟩

private theorem Jet.trace {k : ℕ} {f : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {X P : Matrix (Fin k) (Fin k) ℝ} (hf : Jet f X P) :
    HasDerivAt (fun t => (f t).trace) P.trace 0 := HasDerivAt.fun_sum fun i _ => hf.diff i i

private theorem jet_line {k n : ℕ} (X P : Matrix (Fin k) (Fin n) ℝ) :
    Jet (fun t => X+t • P) X P := by
  refine ⟨by simp,?_⟩
  intro i j
  change HasDerivAt (fun t : ℝ => X i j+t*P i j) (P i j) 0
  simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const (P i j)).const_add (X i j))

/-- The full first variation vanishes in every direction at an equilibrium
satisfying the intertwining and Gram identities; arbitrary feedback perturbations are allowed. -/
theorem stationary_energy {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (hA : Aᵀ=A) (hM : Mᵀ=M) (hw : W*A=M*W) (hg : W*Wᵀ=M*M) :
    fderiv ℝ (energy a A) (W,M)=0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨P,Q⟩
  let w := fun t : ℝ => W+t • P
  let m := fun t : ℝ => M+t • Q
  have jw : Jet w W P := jet_line W P
  have jm : Jet m M Q := jet_line M Q
  have ja : Jet (fun _ => A) A 0 := ⟨rfl,fun i j => hasDerivAt_const 0 (A i j)⟩
  have h₁ := (((jm.mul jw).mul ja).mul jw.transpose).trace
  have h₂ := (((jm.mul jm).mul jw).mul jw.transpose).trace
  have h₄ := (((jm.mul jm).mul jm).mul jm).trace
  have jd := (jw.mul jw.transpose).sub (jm.mul jm)
  have hpen := (jd.mul jd.transpose).trace
  simp only [hg,sub_self,transpose_zero,Matrix.mul_zero,Matrix.zero_mul,zero_add,Matrix.trace_zero] at hpen
  have hder := ((((h₁.const_mul (1/2:ℝ)).sub (h₂.const_mul (1/2:ℝ))).add
    (h₄.const_mul (1/8:ℝ))).sub (hpen.const_mul a))
  have hwt : A*Wᵀ=Wᵀ*M := by simpa only [transpose_mul,hA,hM] using congrArg Matrix.transpose hw
  have ct (B : Matrix (Fin k) (Fin k) ℝ) : (M*B).trace = (B*M).trace := Matrix.trace_mul_comm _ _
  have cycle₁ : (M*Q*M*M).trace=(Q*M*M*M).trace := by
    calc (M*Q*M*M).trace = (M*(Q*M*M)).trace := by simp only [Matrix.mul_assoc]
         _ = _ := ct _
  have cycle₂ : (M*M*Q*M).trace=(Q*M*M*M).trace := by
    calc (M*M*Q*M).trace = (M*(M*Q*M)).trace := by simp only [Matrix.mul_assoc]
         _ = (M*Q*M*M).trace := ct _
         _ = _ := cycle₁
  have cycle₃ : (M*M*M*Q).trace=(Q*M*M*M).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have q₁ : Q*W*A*Wᵀ=Q*M*M*M := by
    rw [Matrix.mul_assoc Q W A,hw,← Matrix.mul_assoc,Matrix.mul_assoc (Q*M) W Wᵀ,hg,← Matrix.mul_assoc]
  have q₂ : Q*M*W*Wᵀ=Q*M*M*M := by rw [Matrix.mul_assoc (Q*M) W Wᵀ,hg,← Matrix.mul_assoc]
  have q₃ : M*Q*W*Wᵀ=M*Q*M*M := by rw [Matrix.mul_assoc (M*Q) W Wᵀ,hg,← Matrix.mul_assoc]
  have p₁ : (M*P*A*Wᵀ).trace=(M*M*P*Wᵀ).trace := by
    rw [Matrix.mul_assoc (M*P) A Wᵀ,hwt,← Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have p₂ : M*W*A*Pᵀ=M*M*W*Pᵀ := by rw [Matrix.mul_assoc M W A,hw,← Matrix.mul_assoc]
  simp only [Matrix.mul_zero,add_zero,Matrix.add_mul,Matrix.trace_add,q₁,q₂,q₃,
    p₁,p₂,cycle₁,cycle₂,cycle₃,mul_zero,sub_zero] at hder
  have hnormal (x y z : ℝ) :
      (1/2:ℝ)*(x+y+z)-(1/2:ℝ)*(x+x+y+z)+(1/8:ℝ)*(x+x+x+x)=0 := by ring
  rw [hnormal] at hder
  have hd := (smooth_energy (k:=k) a A).differentiable (by norm_num) |>.differentiableAt (x:=(W,M))
  change fderiv ℝ (energy a A) (W,M) (P,Q) = (0:ℝ)
  exact (hd.lineDeriv_eq_fderiv (v:=(P,Q))).symm.trans hder.deriv

/-- The energy exactly equals an input spectral level at a reducing equilibrium. -/
theorem energy_at_equilibrium {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (hw : W*A=M*W) (hg : W*Wᵀ=M*M) : energy a A (W,M) = (1/8:ℝ)*(M^4).trace := by
  have h1 : M*W*A*Wᵀ=M*M*M*M := by
    rw [Matrix.mul_assoc M W A,hw,← Matrix.mul_assoc,Matrix.mul_assoc (M*M) W Wᵀ,hg,← Matrix.mul_assoc]
  have h2 : M*M*W*Wᵀ=M*M*M*M := by rw [Matrix.mul_assoc (M*M) W Wᵀ,hg,← Matrix.mul_assoc]
  change (1/2:ℝ)*(M*W*A*Wᵀ).trace-(1/2:ℝ)*(M*M*W*Wᵀ).trace+
    (1/8:ℝ)*(M*M*M*M).trace-a*HebbianQuarticLyapunov.frobSq (W*Wᵀ-M*M)=_
  simp only [h1,h2,hg,sub_self,HebbianQuarticLyapunov.frobSq,transpose_zero,
    Matrix.trace_zero,pow_succ,pow_zero,one_mul,zero_add,mul_zero,sub_zero]

/-- Uniform quadratic error to the exact spectral energy level on any chosen
bounded ball of the actual physical variables. -/
theorem physical_energy_remainder {k n : ℕ} (a R : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ=A) :
    ∃ C>0, ∀ x ∈ Metric.closedBall (0 : State k n) R, ∀ (W : Matrix (Fin k) (Fin n) ℝ)
      (M : Matrix (Fin k) (Fin k) ℝ), (W,M) ∈ Metric.closedBall (0 : State k n) R →
      Mᵀ=M → W*A=M*W → W*Wᵀ=M*M →
      |energy a A x - (1/8:ℝ)*(M^4).trace| ≤ C*‖x-(W,M)‖^2 := by
  obtain ⟨C,hC,h⟩ := compact_stationary_remainder _ (smooth_energy (k:=k) a A) _
    (isCompact_closedBall (0 : State k n) R) (convex_closedBall _ _)
  refine ⟨C,hC,?_⟩
  intro x hx W M hp hm hw hg
  simpa only [energy_at_equilibrium a A W M hw hg] using
    h x hx (W,M) hp (stationary_energy a A W M hA hm hw hg)

/-- Version using the two equilibrium equations from the official statement. -/
theorem physical_equilibrium_remainder {k n : ℕ} (a R τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ=A) :
    ∃ C>0, ∀ x ∈ Metric.closedBall (0 : State k n) R, ∀ (W : Matrix (Fin k) (Fin n) ℝ)
      (M : Matrix (Fin k) (Fin k) ℝ), (W,M) ∈ Metric.closedBall (0 : State k n) R →
      M.PosDef → OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A W M=0 →
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A W M=0 →
      |energy a A x - (1/8:ℝ)*(M^4).trace| ≤ C*‖x-(W,M)‖^2 := by
  obtain ⟨C,hC,h⟩ := physical_energy_remainder (k:=k) a R A hA
  refine ⟨C,hC,?_⟩
  intro x hx W M hyp hp eW eM
  have hc := OMA.HebbianLemmas.hebbian_coupling_identity τ hτ A W M hp
  simp only [eM,eW,Matrix.zero_mul,smul_zero,add_zero] at hc
  have hbase : M⁻¹*W*A = W := sub_eq_zero.mp <|
    (smul_eq_zero.mp eW).resolve_left (by norm_num)
  have hu := (Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit
  have hw : W*A=M*W := by
    have hl := congrArg (fun B => M*B) hbase
    simpa only [← Matrix.mul_assoc,Matrix.mul_nonsing_inv M hu,Matrix.one_mul] using hl
  exact h x hx W M hyp (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq hw (sub_eq_zero.mp hc.symm)

#print axioms physical_equilibrium_remainder
#print axioms physical_energy_remainder
#print axioms energy_at_equilibrium
#print axioms stationary_energy
#print axioms compact_stationary_remainder
#print axioms smooth_energy

end HebbianEnergyTaylor

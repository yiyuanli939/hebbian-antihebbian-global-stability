import HebbianConditionalSlice
import HebbianPhysicalTimeDerivative

namespace HebbianConditionalTangent
open Matrix Set
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat filterAt secant)
open HebbianPhysicalTimeDerivative (coeff)
open HebbianConditionalEnergy
variable {k n : ℕ}
open scoped Matrix.Norms.Elementwise

abbrev weights (v : State k n) : Mat k n := Matrix.of v.1
abbrev feedback (v : State k n) : Mat k k := symOf v.2
noncomputable def variation (z h : State k n) :=
  (feedback z)⁻¹ * (weights h-feedback h*filterAt z)

theorem feedback_sym (v : State k n) : (feedback v).IsSymm := by
  ext i j
  simp only [feedback,symOf,Matrix.of_apply,Matrix.transpose_apply]
  split_ifs <;> grind

private theorem unpack_upper {S : Mat k k} (hs : S.IsSymm) : symOf (upper S)=S := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf,upper,hij]
  · simpa [symOf,upper,hij] using hs.apply i j

/-- Independent feedback-coordinate derivatives unpack to the actual symmetric derivative. -/
theorem entries {h : ℝ → State k n} {I : Set ℝ} {t : ℝ} {b : State k n}
    (hd : HasDerivWithinAt h b I t) :
    (∀ i j, HasDerivWithinAt (fun u => weights (h u) i j) (weights b i j) I t) ∧
    (∀ i j, HasDerivWithinAt (fun u => feedback (h u) i j) (feedback b i j) I t) := by
  refine ⟨fun i j => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hd.fst i) j,?_⟩
  intro i j
  by_cases hij : i ≤ j
  · simpa only [feedback,symOf,Matrix.of_apply,hij,reduceDIte] using
      hasDerivWithinAt_pi.mp hd.snd ⟨(i,j),hij⟩
  · simpa only [feedback,symOf,Matrix.of_apply,hij,reduceDIte] using
      hasDerivWithinAt_pi.mp hd.snd ⟨(j,i),(le_total _ _).resolve_left hij⟩

theorem weights_decompose (z h : State k n) (hp : (feedback z).PosDef) :
    weights h=feedback z*variation z h+feedback h*filterAt z := by
  rw [variation,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),
    Matrix.one_mul,sub_add_cancel]

/-- True variation of the physical field on arbitrary rectangular and symmetric inputs. -/
theorem coeff_blocks (τ : ℝ) {A : Mat n n} (hA : A.IsSymm) (z h : State k n) :
    let D := variation z h
    let F := filterAt z
    weights (coeff τ A z z h)=(2:ℝ) • (D*A-weights h) ∧
      feedback (coeff τ A z z h)=τ⁻¹ • (D*A*Fᵀ+F*A*Dᵀ-feedback h) := by
  intro D F
  have hmid : HebbianEndpointSecant.midpoint F F=F := by
    ext i j
    simp only [HebbianEndpointSecant.midpoint,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  have hS : (D*A*Fᵀ+F*A*Dᵀ).IsSymm := by
    change _ᵀ = _
    simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,hA.eq,Matrix.mul_assoc]
    abel
  let S := D*A*Fᵀ+F*A*Dᵀ
  have hc : secant A z z h = (Matrix.of.symm (D*A),upper S) := by
    rw [HebbianEndpointSecant.secant_apply]
    dsimp only
    change (_,upper (D*A*(HebbianEndpointSecant.midpoint F F)ᵀ+HebbianEndpointSecant.midpoint F F*A*Dᵀ))=_
    rw [hmid]
    rfl
  constructor
  · change Matrix.of ((2:ℝ) • ((secant A z z h).1-h.1))=_
    rw [hc]
    rfl
  · change symOf (τ⁻¹ • ((secant A z z h).2-h.2))=_
    rw [hc]
    have hh := unpack_upper hS
    ext i j
    have he := congrArg (fun m : Mat k k => m i j) hh
    by_cases hij : i ≤ j <;>
      simp only [feedback,symOf,Matrix.of_apply,hij,reduceDIte,Pi.smul_apply,Pi.sub_apply,
        Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at he ⊢ <;> rw [he]

/-- The exact Gram-energy identity along the original fixed-initial-condition
variational equation, evaluated on any one input variation. -/
theorem response_rate {τ : ℝ} (hτ : 0 < τ) {A : Mat n n} (hA : A.IsSymm)
    (z : State k n) (hp : (feedback z).PosDef) {h : ℝ → State k n} {t : ℝ} {I : Set ℝ}
    (hd : HasDerivWithinAt h (coeff τ A z z (h t)) I t) :
    let D := variation z (h t)
    let Y := feedback (h t)
    let e := fun u => energy τ (weights (h u)) (feedback (h u))
    HasDerivWithinAt e (4*(feedback z*(D*A*Dᵀ)).trace +
      2*(1-2*τ)*pair Y Y-4*e t) I t := by
  intro D Y e
  obtain ⟨hdW,hdM⟩ := entries hd
  have hder := (self_deriv _ hdW).sub ((self_deriv _ hdM).const_mul τ)
  apply hder.congr_deriv
  obtain ⟨hw,hm⟩ := coeff_blocks τ hA z (h t)
  simp only [hw,hm]
  have he := energy_rate hτ hA (feedback_sym (h t)) (weights_decompose z (h t) hp)
  dsimp only [e,Y,D]
  linarith only [he]

end HebbianConditionalTangent

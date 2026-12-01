import HebbianConditionalKernelTrace
import HebbianConditionalCoordinates
import HebbianConditionalEnergy
import HebbianConditionalGramPath
import HebbianConditionalGramDerivative

/-! # The true physical variation on a fixed-initial-feedback slice -/

namespace HebbianConditionalVariations

open Matrix Set Filter
open OMA.S_aist_hebbian_antihebbian_global_stability (UT symOf)
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat filterAt secant)
open HebbianConditionalCoordinates (Index EndState weightMatrix feedbackMatrix)
open HebbianConditionalKernelTrace (flatten leftRight)
open HebbianConditionalEnergy (pair energy)
open HebbianPhysicalTimeDerivative (coeff)

variable {k n : ℕ}

private abbrev basisInput (j : Index k n) : State k n := (of.symm (single j.1 j.2 (1:ℝ)),0)
private noncomputable def input (u : Index k n → ℝ) : State k n := ∑ j, u j • basisInput j

private theorem on_input (J : EndState k n) (u : Index k n → ℝ) :
    (weightMatrix J) *ᵥ u = flatten (of (J (input u)).1) ∧
    (feedbackMatrix J) *ᵥ u = flatten (symOf (J (input u)).2) := by
  have he : J (input u) = ∑ j, u j • J (basisInput j) := by simp only [input,map_sum,map_smul]
  constructor
  · funext ⟨i,j⟩
    simp only [he,weightMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,flatten,
      Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,basisInput]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · funext ⟨i,j⟩
    by_cases hij : i ≤ j <;>
      simp only [he,feedbackMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,flatten,
        symOf,hij,reduceDIte,Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,basisInput] <;>
      apply Finset.sum_congr rfl <;> intro l _ <;> ring

private theorem symm_fb (u : UT k → ℝ) : (symOf u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,symOf,Matrix.of_apply]
  split_ifs <;> grind

private theorem diag_mid (F : Mat k n) : HebbianEndpointSecant.midpoint F F = F := by
  ext i j
  simp only [HebbianEndpointSecant.midpoint,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

/-- The diagonal physical secant coefficient acts by the exact differential
of the two physical equations, including every independent feedback entry. -/
theorem coefficient_action (τ : ℝ) {A : Mat n n} (hA : A.IsSymm) (z v : State k n) :
    let X := of v.1
    let Y := symOf v.2
    let F := filterAt z
    let D := (symOf z.2)⁻¹ * (X-Y*F)
    of (coeff τ A z z v).1 = (2:ℝ) • (D*A-X) ∧
    symOf (coeff τ A z z v).2 = τ⁻¹ • (D*A*Fᵀ + F*A*Dᵀ-Y) := by
  intro X Y F D
  have hc : coeff τ A z z v = HebbianPhysicalTimeDerivative.rates τ (secant A z z v-v) := rfl
  rw [hc,HebbianEndpointSecant.secant_apply]
  dsimp only
  rw [diag_mid]
  refine ⟨rfl,?_⟩
  let T := D*A*Fᵀ + F*A*Dᵀ
  have hT : T.IsSymm := by
    change (D*A*Fᵀ + F*A*Dᵀ)ᵀ = _
    simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
      hA.eq,Matrix.mul_assoc,add_comm,T]
  ext i j
  change symOf (τ⁻¹ • (upper T-v.2)) i j = (τ⁻¹ • (T-Y)) i j
  by_cases h : i ≤ j
  · simp [Y,symOf,upper,h]
  · simp only [Y,symOf,Matrix.of_apply,h,reduceDIte,upper,Pi.smul_apply,Pi.sub_apply,
      Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    rw [hT.apply i j]

/-- Each column of both derivative matrices is obtained by applying J' to
its fixed rectangular matrix unit. -/
theorem coordinate_derivs {J : ℝ → EndState k n} {L : EndState k n} {I : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt J L I t) :
    (∀ i j, HasDerivWithinAt (fun s => weightMatrix (J s) i j) (weightMatrix L i j) I t) ∧
    (∀ i j, HasDerivWithinAt (fun s => feedbackMatrix (J s) i j) (feedbackMatrix L i j) I t) := by
  have h (j : Index k n) : HasDerivWithinAt (fun s => J s (basisInput j)) (L (basisInput j)) I t := by
    have hc : HasDerivWithinAt (fun _ : ℝ => basisInput j) 0 I t := hasDerivWithinAt_const _ _ _
    simpa only [map_zero,add_zero,zero_add] using hd.clm_apply hc
  constructor
  · exact fun i j => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (h j).fst i.1) i.2
  · intro ⟨i,i'⟩ j
    by_cases hi : i ≤ i' <;>
      simp only [feedbackMatrix,Matrix.of_apply,symOf,hi,reduceDIte] <;>
      exact hasDerivWithinAt_pi.mp (h j).snd _

theorem coordinate_initial :
    weightMatrix (ContinuousLinearMap.id ℝ (State k n)) = 1 ∧
    feedbackMatrix (ContinuousLinearMap.id ℝ (State k n)) = 0 := by
  constructor
  · ext ⟨i,j⟩ ⟨a,b⟩
    simp [weightMatrix,Matrix.single,Matrix.one_apply,Prod.ext_iff,eq_comm]
  · ext ⟨i,j⟩ ⟨a,b⟩
    simp [feedbackMatrix,symOf]

open HebbianConditionalGramPath (weightedGram gramVelocity)

private theorem flatten_dot {l m : ℕ} (X Y : Mat l m) :
    flatten X ⬝ᵥ flatten Y = pair X Y := by
  simp only [flatten,dotProduct,Fintype.sum_prod_type,HebbianConditionalEnergy.pair_eq_sum]

abbrev Sq (k n : ℕ) := Matrix (Index k n) (Index k n) ℝ

/-- The strong matrix inequality is obtained by testing the true differential
on every rectangular initial variation. The kernel projection may depend on
the state, and the matrix B is shared by all tested variations. -/
theorem strong_shift {τ ℓ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hℓ : 0 ≤ ℓ)
    {A : Mat n n} (hA : A.IsSymm) (hfloor : (A-ℓ • 1).PosSemidef)
    (z : State k n) (hm : (symOf z.2).PosDef) (J : EndState k n) :
    let X := weightMatrix J
    let Y := feedbackMatrix J
    let L := (coeff τ A z z).comp J
    let G := weightedGram τ X Y
    let V := gramVelocity τ X Y (weightMatrix L) (feedbackMatrix L)
    ∃ B : Sq k n, (V+(4:ℝ) • G-(4*ℓ) • ((B*X)ᵀ*(B*X))).PosSemidef ∧
      ((n:ℝ)-k)*(symOf z.2)⁻¹.trace ≤ (Bᵀ*B).trace := by
  intro X Y L G V
  let M := symOf z.2
  let F := filterAt z
  obtain ⟨P,Q,_,_,_,_,htrace,hgain⟩ :=
    HebbianConditionalKernelTrace.kernel_drive_and_trace F hℓ hfloor hm
  let B := leftRight P Q
  refine ⟨B,?_,htrace⟩
  have hsym : (V+(4:ℝ) • G-(4*ℓ) • ((B*X)ᵀ*(B*X))).IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    have hV := (Matrix.isHermitian_iff_isSymm.mp (HebbianConditionalGramPath.velocity_isHermitian
      τ X Y (weightMatrix L) (feedbackMatrix L))).eq
    have hG := (Matrix.isHermitian_iff_isSymm.mp
      (HebbianConditionalGramPath.gram_isHermitian τ X Y)).eq
    change (V+_ - _)ᵀ = _
    simp only [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_mul,
      Matrix.transpose_transpose,show Vᵀ=V from hV,show Gᵀ=G from hG]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym
  intro u
  let v := J (input u)
  let R := of v.1
  let N := symOf v.2
  let D := M⁻¹*(R-N*F)
  have hx : R=M*D+N*F := by
    dsimp only [D]
    rw [← Matrix.mul_assoc, M.mul_nonsing_inv ((M.isUnit_iff_isUnit_det).mp hm.isUnit),Matrix.one_mul,sub_add_cancel]
  have en := HebbianConditionalEnergy.energy_rate (D:=D) hτ hA (symm_fb v.2) hx
  have hn := mul_nonneg (show 0 ≤ 2*(1-2*τ) by linarith)
    (HebbianConditionalEnergy.pair_self_nonneg N)
  have hbound := hgain R D N hx
  have hj := on_input J u
  have hl := on_input L u
  have act := coefficient_action τ hA z v
  have hxr : X *ᵥ u = flatten R := hj.1
  have hyn : Y *ᵥ u = flatten N := hj.2
  have hul : weightMatrix L *ᵥ u = flatten ((2:ℝ) • (D*A-R)) := hl.1.trans (congrArg flatten act.1)
  have hvl : feedbackMatrix L *ᵥ u = flatten (τ⁻¹ • (D*A*Fᵀ+F*A*Dᵀ-N)) :=
    hl.2.trans (congrArg flatten act.2)
  have hb : B *ᵥ flatten R = flatten (P*R*Q) := by
    exact HebbianConditionalKernelTrace.leftRight_mulVec _ _ _
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,sub_nonneg,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,hb,
    G,V,HebbianConditionalGramPath.gram_quad,HebbianConditionalGramPath.velocity_quad,
    hxr,hyn,hul,hvl,flatten_dot]
  change 4*ℓ*((P*R*Q)*(P*R*Q)ᵀ).trace ≤ _
  dsimp only [energy] at en
  linarith only [en,hn,hbound]

/-- All quantities required by the conditional Liouville comparison, for the
actual fundamental map, are constructed along the given finite-time path.
Only its initial value and its true physical variational ODE are assumed. -/
theorem path_gram {τ ℓ T : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hℓ : 0 ≤ ℓ)
    {A : Mat n n} (hA : A.IsSymm) (hfloor : (A-ℓ • 1).PosSemidef)
    {z : ℝ → State k n} (hm : ∀ t ∈ Icc 0 T, (symOf (z t).2).PosDef)
    {J : ℝ → EndState k n} (hJ₀ : J 0 = ContinuousLinearMap.id ℝ _)
    (hJ : ∀ t ∈ Icc 0 T, HasDerivWithinAt J ((coeff τ A (z t) (z t)).comp (J t)) (Icc 0 T) t) :
    ∃ G V B : ℝ → Sq k n, (G 0).det = 1 ∧ ∀ t ∈ Icc 0 T,
      (G t).PosDef ∧ ((weightMatrix (J t))ᵀ*weightMatrix (J t)-G t).PosSemidef ∧
      (∀ i j, HasDerivWithinAt (fun r => G r i j) (V t i j) (Icc 0 T) t) ∧
      (V t+(4:ℝ) • G t-(4*ℓ) • ((B t*weightMatrix (J t))ᵀ*(B t*weightMatrix (J t)))).PosSemidef ∧
      ((n:ℝ)-k)*(symOf (z t).2)⁻¹.trace ≤ ((B t)ᵀ*B t).trace := by
  classical
  let X := fun t => weightMatrix (J t)
  let Y := fun t => feedbackMatrix (J t)
  let L := fun t => (coeff τ A (z t) (z t)).comp (J t)
  let G := fun t => weightedGram τ (X t) (Y t)
  let V := fun t => gramVelocity τ (X t) (Y t) (weightMatrix (L t)) (feedbackMatrix (L t))
  have h0 : G 0 = 1 := by
    simp only [G,X,Y,weightedGram,hJ₀,coordinate_initial.1,coordinate_initial.2,
      Matrix.transpose_one,Matrix.transpose_zero,Matrix.mul_one,Matrix.mul_zero,smul_zero,sub_zero]
  have hd (t) (ht : t ∈ Icc 0 T) (i j) : HasDerivWithinAt (fun r => G r i j) (V t i j) (Icc 0 T) t :=
    HebbianConditionalGramPath.gram_entries_deriv τ (coordinate_derivs (hJ t ht)).1
      (coordinate_derivs (hJ t ht)).2 i j
  have hpt (t) (ht : t ∈ Icc 0 T) : ∃ B : Sq k n,
      (V t+(4:ℝ) • G t-(4*ℓ) • ((B*X t)ᵀ*(B*X t))).PosSemidef ∧
      ((n:ℝ)-k)*(symOf (z t).2)⁻¹.trace ≤ (Bᵀ*B).trace :=
    strong_shift hτ hhalf hℓ hA hfloor (z t) (hm t ht) (J t)
  let B (t : ℝ) := if ht : t ∈ Icc 0 T then (hpt t ht).choose else 0
  have hB (t) (ht : t ∈ Icc 0 T) :
      (V t+(4:ℝ) • G t-(4*ℓ) • ((B t*X t)ᵀ*(B t*X t))).PosSemidef ∧
      ((n:ℝ)-k)*(symOf (z t).2)⁻¹.trace ≤ ((B t)ᵀ*B t).trace := by
    simpa only [B,dif_pos ht] using (hpt t ht).choose_spec
  have hshift (t) (ht : t ∈ Icc 0 T) : (V t+(4:ℝ) • G t).PosSemidef := by
    have hp : ((B t*X t)ᵀ*(B t*X t)).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (B t*X t)
    simpa only [sub_add_cancel] using (hB t ht).1.add (hp.smul (show 0 ≤ 4*ℓ by positivity))
  refine ⟨G,V,B,by rw [h0,Matrix.det_one],fun t ht => ?_⟩
  exact ⟨HebbianConditionalGramPath.posDef_of_shifted_nonneg (h0 ▸ Matrix.PosDef.one)
    (fun r _ => HebbianConditionalGramPath.gram_isHermitian τ (X r) (Y r)) hd hshift ht,
    HebbianConditionalGramDerivative.gram_dominated τ hτ.le (X t) (Y t),hd t ht,hB t ht⟩

end HebbianConditionalVariations

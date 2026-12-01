import HebbianEndpointSecant
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Differentiating a separated physical feedback spectral projection

The basis is frozen at one time. Idempotence determines the within-cluster
entries, while commutation with the feedback determines the cross-cluster
entries. The quadratic errors have zero derivative without assuming a
derivative of the projection or of any eigenvector. -/

namespace HebbianSpectralProjectorDerivative

open Set Filter Matrix Asymptotics
open scoped Topology
open OMA.S_aist_hebbian_antihebbian_global_stability (IsSolution rhsM)
open HebbianEndpointSecant (Mat)

variable {k n : ℕ} {t : ℝ} {S : Set ℝ}

private theorem product_zero_deriv {f g : ℝ → ℝ} (hf : f t = 0) (hg : g t = 0)
    (hfO : f =O[𝓝[S] t] (fun r => r-t))
    (hgO : g =O[𝓝[S] t] (fun r => r-t)) :
    HasDerivWithinAt (fun r => f r * g r) 0 S t := by
  have hz : Tendsto (fun r : ℝ => r-t) (𝓝[S] t) (𝓝 0) := by
    apply tendsto_sub_nhds_zero_iff.mpr
    exact continuousWithinAt_id
  have ho := hfO.mul_isLittleO ((isLittleO_one_iff ℝ).mpr (hgO.trans_tendsto hz))
  apply HasDerivWithinAt.of_isLittleO
  simpa only [hf,hg,mul_zero,sub_zero,smul_zero,Pi.mul_def, mul_one] using ho

/-- A product of two locally linearly small matrix increments has zero
time derivative entrywise even if neither increment has a derivative. -/
theorem quadratic_deriv {F G : ℝ → Mat k k} (hf : F t = 0) (hg : G t = 0)
    (hfO : ∀ i j, (fun r => F r i j) =O[𝓝[S] t] (fun r => r-t))
    (hgO : ∀ i j, (fun r => G r i j) =O[𝓝[S] t] (fun r => r-t))
    (i j : Fin k) : HasDerivWithinAt (fun r => (F r * G r) i j) 0 S t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun v _ =>
    product_zero_deriv (by simp [hf] : F t i v = 0) (by simp [hg] : G t v j = 0)
      (hfO i v) (hgO v j))
  simpa only [Matrix.mul_apply, Finset.sum_const_zero] using h

private theorem idempotent_increment (P U : Mat k k) (hP : P*P=P) (hU : U*U=U) :
    P*(U-P)+(U-P)*P-(U-P) = -((U-P)*(U-P)) := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,hP,hU]
  abel

private theorem commuting_increment (M P N U : Mat k k) (hP : M*P=P*M) (hU : N*U=U*N) :
    M*(U-P)-(U-P)*M = P*(N-M)-(N-M)*P + (U-P)*(N-M) - (N-M)*(U-P) := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,hP,hU]
  abel

/-- At a frozen eigenbasis the projection derivative is zero inside either
cluster and is the cross-cluster divided difference outside; eigenvalues
may be repeated freely inside a cluster. -/
theorem projector_deriv {M P : ℝ → Mat k k} {V : Mat k k} {μ p : Fin k → ℝ}
    (ht : t ∈ S) (hM : M t = diagonal μ) (hP : P t = diagonal p)
    (hp : ∀ i, p i = 0 ∨ p i = 1)
    (hgap : ∀ i j, p i ≠ p j → μ i ≠ μ j)
    (hid : ∀ r ∈ S, P r * P r = P r)
    (hcom : ∀ r ∈ S, M r * P r = P r * M r)
    (hV : ∀ i j, HasDerivWithinAt (fun r => M r i j) (V i j) S t)
    (hPO : ∀ i j, (fun r => P r i j - P t i j) =O[𝓝[S] t] (fun r => r-t))
    (i j : Fin k) : HasDerivWithinAt (fun r => P r i j)
      (if p i = p j then 0 else (p i - p j) * V i j / (μ i - μ j)) S t := by
  let E := fun r => P r - P t
  let D := fun r => M r - M t
  have hE0 : E t = 0 := sub_self _
  have hD0 : D t = 0 := sub_self _
  have hDO (i j) : (fun r => D r i j) =O[𝓝[S] t] (fun r => r-t) :=
    (hV i j).hasFDerivWithinAt.isBigO_sub
  have hee := quadratic_deriv hE0 hE0 hPO hPO i j
  have hed := quadratic_deriv hE0 hD0 hPO hDO i j
  have hde := quadratic_deriv hD0 hE0 hDO hPO i j
  by_cases same : p i = p j
  · rw [if_pos same]
    have hne : p i + p j - 1 ≠ 0 := by rcases hp j with h|h <;> rw [same,h] <;> norm_num
    have hh := ((hee.neg.div_const (p i + p j - 1)).add_const (P t i j))
    apply (hh.congr_of_mem (fun r hr => ?_) ht).congr_deriv (by simp)
    have eqn := congrArg (fun Y : Mat k k => Y i j)
      (idempotent_increment (P t) (P r) (hid t ht) (hid r hr))
    change (P t * E r + E r * P t - E r) i j = -(E r * E r) i j at eqn
    rw [hP] at eqn
    simp only [Matrix.sub_apply,Matrix.add_apply,diagonal_mul,mul_diagonal] at eqn
    change P r i j = -(E r * E r) i j / (p i + p j - 1) + P t i j
    apply (sub_eq_iff_eq_add).mp
    apply (eq_div_iff hne).mpr
    change E r i j * (p i + p j - 1) = _
    linarith only [eqn]
  · rw [if_neg same]
    have hne := sub_ne_zero.mpr (hgap i j same)
    have hd := (hV i j).sub_const (M t i j)
    have hh := ((((hd.const_mul (p i - p j)).add hed).sub hde).div_const (μ i - μ j)).add_const (P t i j)
    apply (hh.congr_of_mem (fun r hr => ?_) ht).congr_deriv (by simp)
    have eqn := congrArg (fun Y : Mat k k => Y i j)
      (commuting_increment (M t) (P t) (M r) (P r) (hcom t ht) (hcom r hr))
    change (M t * E r - E r * M t) i j =
      (P t * D r - D r * P t + E r * D r - D r * E r) i j at eqn
    rw [hM,hP] at eqn
    simp only [Matrix.sub_apply,Matrix.add_apply,diagonal_mul,mul_diagonal] at eqn
    change P r i j = ((p i - p j) * D r i j + (E r * D r) i j - (D r * E r) i j) /
      (μ i - μ j) + P t i j
    apply (sub_eq_iff_eq_add).mp
    apply (eq_div_iff hne).mpr
    change E r i j * (μ i - μ j) = _
    linarith only [eqn]

/-- Hold the basis fixed rather than differentiating individual eigenvectors. -/
theorem rotate_derivative {M : ℝ → Mat k k} {V : Mat k k} (U : Mat k k)
    (h : ∀ i j, HasDerivWithinAt (fun r => M r i j) (V i j) S t) (i j : Fin k) :
    HasDerivWithinAt (fun r => (Uᵀ * M r * U) i j) ((Uᵀ * V * U) i j) S t := by
  have hleft (l : Fin k) : HasDerivWithinAt (fun r => (Uᵀ * M r) i l) ((Uᵀ * V) i l) S t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun m _ => (h m l).const_mul (Uᵀ i m))
  exact HasDerivWithinAt.fun_sum (u := Finset.univ) (fun l _ => (hleft l).mul_const (U l j))

/-- Original physical solution, in the fixed frame at t. The projection path
only needs the off-time displacement bound, idempotence and commutation. -/
theorem physical_projector_deriv {τ : ℝ} {A : Mat n n}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    (U : Mat k k) (P : ℝ → Mat k k) {μ p : Fin k → ℝ} (ht : t ∈ S) (hS : S ⊆ Ici 0)
    (hM : Uᵀ * of (M t) * U = diagonal μ) (hP : P t = diagonal p)
    (hp : ∀ i, p i = 0 ∨ p i = 1) (hgap : ∀ i j, p i ≠ p j → μ i ≠ μ j)
    (hid : ∀ r ∈ S, P r * P r = P r)
    (hcom : ∀ r ∈ S, (Uᵀ * of (M r) * U) * P r = P r * (Uᵀ * of (M r) * U))
    (hPO : ∀ i j, (fun r => P r i j - P t i j) =O[𝓝[S] t] (fun r => r-t))
    (i j : Fin k) : HasDerivWithinAt (fun r => P r i j)
      (if p i = p j then 0 else (p i - p j) * (Uᵀ * rhsM τ A (of (W t)) (of (M t)) * U) i j /
       (μ i - μ j)) S t := by
  apply projector_deriv ht hM hP hp hgap hid hcom _ hPO
  apply rotate_derivative
  intro i j
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol t (hS ht)).2.2 i) j).mono hS

end HebbianSpectralProjectorDerivative

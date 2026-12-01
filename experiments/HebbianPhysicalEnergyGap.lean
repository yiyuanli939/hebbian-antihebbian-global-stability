import HebbianEnergyTaylor
import HebbianQuarticLevels
import HebbianCompactRepair

/-! On a compact interior box the energy of the actual state differs from
a fixed discrete spectral level by at most a constant times squared velocity. -/
namespace HebbianPhysicalEnergyGap

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius

theorem approximation_by_levels {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (τ : ℝ) (hτ : τ ≠ 0) (B : ℝ) (hB : 0 < B) :
    ∃ ε > 0, ∃ C > 0, ∀ (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ),
      M.PosDef → ‖M‖ ≤ B → ‖M⁻¹‖ ≤ B → ‖W‖ ≤ B →
      let v : HebbianEnergyTaylor.State k n := (rhsW A W M, rhsM τ A W M)
      ‖v‖ < ε → ∃ q ∈ HebbianQuarticLevels.levels k hA,
        |HebbianEnergyTaylor.energy a A (W,M)-q| ≤ (C*‖v‖)^2 := by
  obtain ⟨ε,hε,K,hK,hrepair⟩ := HebbianCompactRepair.nearby_equilibrium k A hA τ hτ B hB
  let R := B+K*ε
  obtain ⟨L,hL,hTaylor⟩ := HebbianEnergyTaylor.physical_equilibrium_remainder (k:=k) a R τ hτ A
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  refine ⟨ε/2,half_pos hε,(Real.sqrt L)*(2*K),by positivity,?_⟩
  intro W M hp bm bi bw v hv
  let s := ‖rhsM τ A W M‖+‖rhsW A W M‖
  have hs : s ≤ 2*‖v‖ := by
    have hP := norm_fst_le v
    have hQ := norm_snd_le v
    change ‖rhsW A W M‖ ≤ ‖v‖ at hP
    change ‖rhsM τ A W M‖ ≤ ‖v‖ at hQ
    dsimp only [s]
    linarith
  have hsmall : s < ε := by linarith
  obtain ⟨W₀,M₀,p₀,eW,eM,he⟩ := hrepair W M hp bm bi bw hsmall
  change ‖M-M₀‖+‖W-W₀‖ ≤ K*s at he
  have hd : ‖((W,M):HebbianEnergyTaylor.State k n)-(W₀,M₀)‖ ≤ K*s := by
    rw [Prod.norm_def]
    apply max_le
    · change ‖W-W₀‖ ≤ K*s
      linarith [norm_nonneg (M-M₀)]
    · change ‖M-M₀‖ ≤ K*s
      linarith [norm_nonneg (W-W₀)]
  have hx : ‖((W,M):HebbianEnergyTaylor.State k n)‖ ≤ B := max_le bw bm
  have hX : (W,M) ∈ Metric.closedBall (0:HebbianEnergyTaylor.State k n) R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.trans (le_add_of_nonneg_right (mul_nonneg hK.le hε.le))
  have hY : (W₀,M₀) ∈ Metric.closedBall (0:HebbianEnergyTaylor.State k n) R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have tri := dist_triangle (0:HebbianEnergyTaylor.State k n) (W,M) (W₀,M₀)
    rw [dist_zero_left,dist_zero_left,dist_eq_norm] at tri
    exact tri.trans (add_le_add hx (hd.trans (mul_le_mul_of_nonneg_left hsmall.le hK.le)))
  have hh := hTaylor (W,M) hX W₀ M₀ hY p₀ eW eM
  have horth := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ A W₀ M₀ p₀ eW eM
  have hinter := HebbianEquilibriumCluster.equilibrium_intertwines p₀ eW
  refine ⟨(M₀^4).trace/8,HebbianQuarticLevels.equilibrium_mem hA p₀ horth hinter,?_⟩
  have hdist := hd.trans (mul_le_mul_of_nonneg_left hs hK.le)
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hconst : (Real.sqrt L*(2*K)*‖v‖)^2 = L*(K*(2*‖v‖))^2 := by
    calc (Real.sqrt L*(2*K)*‖v‖)^2 = (Real.sqrt L)^2*(K*(2*‖v‖))^2 := by ring
         _ = _ := by rw [Real.sq_sqrt hL.le]
  rw [hconst]
  have hval : (M₀^4).trace/8=(1/8:ℝ)*(M₀^4).trace := by ring
  rw [hval]
  exact hh.trans (mul_le_mul_of_nonneg_left hpow hL.le)

#print axioms approximation_by_levels

end HebbianPhysicalEnergyGap

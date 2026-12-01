import HebbianConditionalPhysicalGain
import HebbianCertifiedSaddles

namespace HebbianConditionalWindowEndgame

/-- All output dimensions and all allowed physical time constants, with the
original positive-definite initial-feedback and exceptional-set quantifiers. -/
theorem official : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main := by
  apply HebbianCertifiedSaddles.main_of_persistence
  apply HebbianConditionalPersistence.persistence
  intro n k hk hkn A hA τ hτ hhalf
  exact HebbianConditionalPhysicalGain.gain hk hkn hτ hhalf hA

end HebbianConditionalWindowEndgame

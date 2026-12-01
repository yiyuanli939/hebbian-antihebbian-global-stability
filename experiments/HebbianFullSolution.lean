import HebbianConditionalPhysicalGain
import HebbianCertifiedInterior
import HebbianSaddleAvoidance

/-! All parameter values, all allowable spectral multiplicities, and the
official simultaneous quantifier over solutions at every good initial point. -/
namespace HebbianFullSolution

theorem persistence : ClaudeHebbianEndgame.Persistence :=
  HebbianConditionalPersistence.persistence fun _ _ hk hkn _ hA _ hτ hhalf =>
    HebbianConditionalPhysicalGain.gain hk hkn hτ hhalf hA

theorem solution : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main :=
  ClaudeHebbianEndgame.main_of_parts persistence HebbianCertifiedInterior.interior_convergence
    HebbianSaddleAvoidance.saddle_avoidance

end HebbianFullSolution

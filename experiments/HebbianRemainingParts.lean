import HebbianCertifiedInterior
import ClaudeHebbianBridges

namespace HebbianRemainingParts

/-- The certified interior point limit discharges the convergence premise of the
official reduction. The exceptional sets for persistence and saddle avoidance
are combined by the endgame theorem. -/
theorem main_of_persistence_and_saddle_avoidance
    (hp : ClaudeHebbianEndgame.Persistence) (hs : ClaudeHebbianBridges.SaddleAvoidanceSpan) :
    type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main :=
  ClaudeHebbianEndgame.main_of_parts hp HebbianCertifiedInterior.interior_convergence
    (ClaudeHebbianBridges.saddleAvoidance_of_span hs)

#print axioms main_of_persistence_and_saddle_avoidance

end HebbianRemainingParts

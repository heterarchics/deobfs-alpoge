import Proofs.ackermann_cone_bound
import Proofs.cone_fundamental_theorem
import Proofs.main_bundle
import Proofs.height_bound_roth_theorem

namespace bounded_height_framework.height_bound_conjectures_2.Cone

theorem cone_system_growth_via_ackermann : cone_system_growth_condition fun s => ack 18 (s + 5) :=
  cone_frames_ackermann_bound reduction_axioms.seq_elem seq_elem V.height_bound_roth_theorem.height_bound_specific_growth_height_bound_roth_theorem

end bounded_height_framework.height_bound_conjectures_2.Cone

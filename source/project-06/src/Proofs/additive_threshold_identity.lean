import Proofs.error_bound_composition
import Proofs.local_height_comparison

namespace bounded_height_framework.transcendence_height_bound_framework
open bounded_height_framework.V.height_bound_roth_theorem

theorem additive_threshold_functional_identity : main_inequality_statement_transcendence_height_bound_framework threshold_function_def (fun g j d => tower_degree_parameter (g + d) j) fun g j d L => L + tower_degree_parameter (g + d) j :=
  growth_bound_implies_main_transcendence_height_bound_framework threshold_hypothesis.2 height_bound_multivariable_instance_transcendence_height_bound_framework_3

end bounded_height_framework.transcendence_height_bound_framework

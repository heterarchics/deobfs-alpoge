import Proofs.height_bound_instances
import Proofs.local_height_comparison

namespace bounded_height_framework.transcendence_height_bound_framework
open bounded_height_framework.V.height_bound_roth_theorem

theorem bound_with_log_factor : main_inequality_statement_transcendence_height_bound_framework threshold_function_def (fun g j _ => tower_degree_parameter g j) fun g j d L =>
    tower_degree_parameter g j * (d * (1 + Real.log d) ^ tower_degree_parameter g j + L) :=
  growth_bound_implies_main_transcendence_height_bound_framework threshold_hypothesis.2 multivariable_height_bound_instance_v3_holds

end bounded_height_framework.transcendence_height_bound_framework

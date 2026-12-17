import Proofs.minkowski_approximation
import Proofs.tower_exponent_height_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure
open entropy_decomposition_determinant NumberField

def bounded_estimate_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : problem_data) (s : module_map_teichmuller.sieve_parameter_context) (m : ℕ) (J : ℝ),
  E.local_field_graph_evaluation.lie_submodule_congruence_data T s m → rules_have_short_pl T → threshold_time (tower_exponent_bound_main_estimates_and_descent T.n) (tower_height_bound_main_estimates_and_descent T.n m) F ≤ J →
    number_field_approximation_algebraic_number_theory_minkowski F T s m (tower_height_bound_main_estimates_and_descent T.n m) J

end bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure

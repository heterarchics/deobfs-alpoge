import Proofs.parametrized_height_bounds
import Proofs.iterated_power_growth_bound

namespace bounded_height_framework.number_field_height
open diophantine_approximation_height_bounds (sub_fin_succ)
open algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure

def hilbert_iris_conjunction : Prop := (main_auxiliary_statement fun g => sub_fin_succ 3 (10 ^ 23 * (g + 1) ^ 60)) ∧
  (auxiliary_singularity_bound fun g => sub_fin_succ 3 (10 ^ 26 * (g + 1) ^ 30)) ∧ auxiliary_height_bound_single fun g => sub_fin_succ 3 (10 ^ 26 * (g + 1) ^ 30)

end bounded_height_framework.number_field_height

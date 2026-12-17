import Proofs.minkowski_combined_bounds
import Proofs.degree_bound_inequalities
import Proofs.height_degree_reduction
import Proofs.polynomial_inequality_minkowski
import Proofs.diophantine_height_bound
import Proofs.height_nonneg_bounds
import Proofs.schanuel_height_bound
import Proofs.height_basic_lemmas
import Proofs.log_height_nonneg
import Proofs.root_height_computability
import Proofs.minkowski_discriminant_bound
import Proofs.factorial_log_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.D

theorem bounded_function_implies_growth_condition {B : ℕ → ℕ} (hB : nonzero_reduction_uniform_bound B) : uniform_height_bound_exists_algebraic_number_theory_minkowski (main_bound_function B) :=
  uniform_height_bound_from_combined_parameters _ _ _ _ _ compute_bound_expression_properties satisfies_algebraic_number_theory_minkowski_2 satisfies_algebraic_number_theory_minkowski_3 auxiliary_polynomial_condition_combined_holds opaque_main_result_applies instance_irreducibility_height_bounds_3 hB

theorem scaled_factorial_growth_condition {B : ℕ → ℕ} (hB : nonzero_reduction_uniform_bound B) :
    explicit_root_height_bound fun a N _ => 9 * main_bound_function B a N * (main_bound_function B a N).factorial :=
  factorial_bound_condition_holds _ bound_by_factorial_log_discriminant_algebraic_number_theory_minkowski_3 (bounded_function_implies_growth_condition hB)

theorem main_result_under_hypotheses_algebraic_number_theory_minkowski {B : ℕ → ℕ} (hB : nonzero_reduction_uniform_bound B) (hU : height_bound_transcendence.pi_transcendence_via_valuation)
    (hG : height_bound_transcendence.integrality_step) (hC : height_bound_transcendence.auxiliary_polynomial_construction_height_bound_transcendence) (hD : height_bound_transcendence.norm_degree_bound)
    (hO : height_bound_transcendence.shift_degree_preservation_statement) : bivariate_root_height_bound (global_degree_parameter (main_bound_function B)) :=
  global_bound_from_auxiliary_lemma _ compute_bound_expression_properties (schanuel_implies_auxiliary_height schanuel_height_bound_main_result hU hG hC hD hO)
    (bounded_function_implies_growth_condition hB)

end bounded_height_framework.algebraic_number_theory_minkowski

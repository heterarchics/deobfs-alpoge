import Proofs.vojta_inequality_bounds
import Proofs.main_hypotheses_bundle
import Proofs.opaque_implication_2
import Proofs.valuation_approximation_5
import Proofs.core_instance_hypotheses
import Proofs.main_approximation_theorem_2

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

theorem valuation_bound_implication_main_approximation_theorem (c : reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation) (v : Val.entropy_admissibility) (d : derivation_nondegeneracy) : main_existence_statement_scheme_height_bounds → main_theorem_statement_scheme_height_bounds :=
  have p := main_hypotheses_bundle
  have m := opaque_hypothesis_implies_conclusion p
  have k := valuation_implication_chain_main_approximation_theorem c p v v.power_sum_newton_identity m.pole
  have r := galois_fixed_rationality c p
  main_theorem_result p (finite_set_implication_from_adelic_and_dependence (main_result_holds_2 p m.split (main_theorem_instance_main_approximation_theorem d)) m.chi_norm_sq_vanishes m.coords) k.form
    (main_inequality_holds p m k.form (implies_main_statement p) (auxiliary_bound_implication_holds p k (valuation_module_level c k.eq)) (strengthened_from_main p m (main_statement_from_hypotheses p v k.form
      (height_bound_conditional_main_approximation_theorem_3 v m.pole (galois_transfer_main_proof p v (galois_invariance_main_result v)) (finiteness_conditional_main_approximation_theorem_3 v k.form) (integrality_closure_properties p r))
      (basic_perturbation_from_hypotheses p k.form (valuation_subring_implication_holds_main_approximation_theorem v) (main_result_23 v (galois_invariance_main_result v)) (wronskian_decay_from_box_twist_condition v) (main_approximation_under_valuation_hypothesis v))
      (matrix_perturbation_from_hypotheses v r k.form (perturbation_stability_conditional_holds v)))) (partial_sum_bound_holds p (divisor_height_bound_from_hypothesis p)))

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem

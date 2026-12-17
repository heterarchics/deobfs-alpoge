import Proofs.hypothesis_bundle_transcendence
import Proofs.ackermann_approximation_bounds
import Proofs.ackermann_growth_bound
import Proofs.iterated_shift_divisibility_bounds
import Proofs.pi_form_moller_identity
import Proofs.analytic_derivative_composition
import Proofs.gaussian_approximation_symmetry
import Proofs.shifted_gaussian_approx
import Proofs.implies_nondegeneracy
import Proofs.homogeneous_eval_ideal
import Proofs.algebraic_dependence_transfer_2
import Proofs.lie_slice_specialization
import Proofs.analytic_weierstrass_bound

set_option autoImplicit false
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds axiom_bundle_derivations

theorem main_conjecture_statement_holds_approximation_growth_bounds : base_data_existence_prop :=
  G.period_domain_main_conjecture (axiom_bundle_derives_period_domain_axiom ⟨⟩) (derive_symplectic_action_axiom ⟨⟩) (derive_sym_action_and_group_cocycle ⟨⟩) (derive_lie_subalgebra_closure_and_nilpotency_transfer ⟨⟩) (analytic_closure_implies_lie_subalgebra_propagation ⟨⟩) (lie_algebra_local_bound_local_chart_construction ⟨⟩) (prop_1_x ⟨⟩)
    (bounded_coeff_degree_bound_from_axioms ⟨⟩)

theorem epsilon_index : J.lie_lattice_structured_proposition :=
  ⟨top J.finset_membership_characterization, main_conjecture_statement_holds_approximation_growth_bounds, P.implies_nondegeneracy_holds J.weighted_step_sum (E.tm_instance J.weighted_step_sum) E.shifted_gaussian_approximation_result_gaussian_approximation, P.implies_analyticity_conditions_holds, bounded_set_by_valuation.opaque_polynomial_dependence_conclusion, P.implies_final_result_instance, C.existence_of_bound_via_main_result, lie_algebra_divisibility_approximation_growth_bounds_3,
    Q.algebraic_dependence_transfer_holds, Q.diophantine_consequence_from_lie_slice (prop_13_axiom_bundle_derivations ⟨⟩) (analytic_closure_implies_arithmetic_group_properties ⟨⟩) (prop_F_holds_axiom_bundle_derivations_3 ⟨⟩) (prop_12_adjoin_divisibility_from_axioms ⟨⟩) (prop_4 ⟨⟩) (index_finset_sigma_from_axioms ⟨⟩)
      (bounded_coeff_degree_bound_from_axioms ⟨⟩)⟩

theorem good_implies_target : reduction_axioms := J.property_from_good epsilon_index

end approximation_growth_bounds

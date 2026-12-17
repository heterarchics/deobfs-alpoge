import Proofs.height_bound_roth_hypotheses
import Proofs.diophantine_approximation_height_bound
import Proofs.product_formula_axioms
import Proofs.dirichlet_approximation
import Proofs.orthogonal_complement_lie_bracket
import Proofs.seminorm_integer_vectors
import Proofs.padic_integral_submodule_basis
import Proofs.wronskian_dual_height_bound
import Proofs.derivation_extension_2
import Proofs.partial_derivative_substitution

namespace bounded_height_framework.V.height_bound_roth_theorem
open bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.four_distinct_indices bounded_height_framework.diophantine_approximation_bounds.entropy_method_data

theorem pole_instance : verification_structure_A :=
  have s := pullback_context.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold
  { nonempty_extension_existence_valuation_ideal_multiplicative_properties := modular_forms_eisenstein_galois.main_hypotheses_bundle
    short := modular_forms_eisenstein_galois.dirichlet_implies_simultaneous_approximation modular_forms_eisenstein_galois.dirichlet_approximation_property_holds modular_forms_eisenstein_galois.integral_basis_property_derivation_approximation_main
    bracket := modular_forms_eisenstein_galois.bracket_instance_exists
    build_covering_data := modular_forms_eisenstein_galois.implies_prop_instance_exists modular_forms_eisenstein_galois.bracket_instance_exists
    pm_map_sigma_mul_G_identity := derivation_logarithmic_matrix.dual_exists_theorem
    ext := derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2
    closure := main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_3
    lift := height_bound_framework_2.recursive_height_bound_chain.extension_field_existence_2
    cut := height_bound_framework_2.recursive_height_bound_chain.main_result_module_height_bound_descent_and_lift
    tower_growth_function_number_field_approximation_and_witt_vectors := growth_hierarchy_axioms_hold
    parameters := fun a => double_successor_property s a 0
    factor := fun a => s.factor a _ _ (iterate_divisibility (i := 1) (j := 2) s.f_is_additive) (successor_preserves_property s a s.root 0)
      (successor_preserves_property s a s.height 0)
    normalized_weyl_element := One.main_height_bound_result_hensel_lift_main_2 }

end bounded_height_framework.V.height_bound_roth_theorem

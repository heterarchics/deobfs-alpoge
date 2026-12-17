import Proofs.adjoin_basis_avoidance
import Proofs.prop_implication_instance
import Proofs.hahn_series_algebra
import Proofs.discriminant_fiber_algebra_2
import Proofs.local_normal_form_implication
import Proofs.kernel_lift_kaehler
import Proofs.subalgebra_genus_discriminant
import Proofs.lattice_reduction_family
import Proofs.discriminant_separability
import Proofs.nonvanishing_tuple
import Proofs.box_twist_analytic
import Proofs.lattice_reduction_genus
import Proofs.separable_shift_specialization
import Proofs.trace_property_holds
import Proofs.trace_coefficient_valuation
import Proofs.duality_factorization_transfer
import Proofs.integrally_closed_characterization
import Proofs.high_power_linear_factor
import Proofs.discriminant_fiber_uniqueness
import Proofs.opaque_implication_chain_7
import Proofs.monic_scalar_uniqueness
import Proofs.scaling_invariance
import Proofs.curve_embedding_separation
import Proofs.large_cardinality_conclusion
import Proofs.curve_not_poly_ring

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra

theorem seq_elem : valuation_subring_axioms where
  lattice_reduction_axioms := lattice_reduction_axioms_instance
  disc_and_sep := discriminant_and_separability_holds
  graded_unit_scaling_alg_hom := scaling_invariance_main_result
  avoid := chinese_remainder_avoidance_for_finite_groups
  degenerate := kaehler_differential_rank_bound
  high_power_in_subalgebra := high_power_of_linear_factor_in_subalgebra_holds
  subalgebra_genus_properties_2 := main_result_177
  monic_discriminant := subalgebra_genus_discriminant_implication
  lattice := trace_property_holds
  leading := nonvanishing_tuple_implies_coefficient_valuation_bound
  disc_universal_over_ring := main_result_conclusion_a
  resultant_chain_conclusion := opaque_conclusion_b_chain
  family := lattice_reduction_family_prop
  uniform_discriminant := conclusion_c_established
  section_space_on_open := box_twist_implies_analytic_characterization
  conn_near_roots := prop_implication_chain_a_instance
  conclusion_f_2 := conclusion_f_holds
  conclusion_g_2 := conclusion_g_holds
  separating_polynomial_def := main_transcendental_result_holds
  frames := ax_cost_function_theorem
  derivation_existence_weierstrass := main_result_conclusion_i
  discriminant_fiber_aux := aux_prop_analytic_shift_and_subalgebra
  aux_prop_3 := arithmetic_specialization_injectivity_discriminant_fiber_algebra
  bogomolov_main_from_period := auxiliary_prop_implies_bogomolov_main

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra

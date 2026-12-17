import Proofs.valuation_dichotomy_height
import Proofs.birational_geometry_cone_bound
import Proofs.schneider_height_inequality

namespace derivation_frame_existence

open bounded_height_framework_2 bounded_height_framework_2.main_multivariable_approximation

theorem main_assumptions_bundle_conclusion : main_assumptions_bundle :=
  have i := cone_bound_implication_chain.boundary_divisor_structure_holds
  have s := cone_bound_implication_chain.seq_elem
  have t := schneider_transcendence_height.seq_elem
  ⟨t.compactness, t.h_aeval_inj_height t.galois_inv_kahler t.galois_preserving_kahler_2, t.evaluation, schneider_transcendence_height.main_height_inequality_schneider_transcendence_height_2,
    s.subalg_deriv_stability i.resolution i.principal i.scheme_covering_implication (s.ideal_gen_implies_chain i.ideal_generation_prop_2), i.analytic_solution_set,
    i.cauchy_integral_torus_2, i.analytic_solution_data, i.deriv_compat_2, i.second_derivative_axioms_2, i.lin_indep_from_norm, i.bounded_ratio_impl,
    i.lin_indep_weighted_bound, i.bounded_lin_indep, i.span_to_transcendence_basis_existence_main, schneider_transcendence_height.finite_solution_set_property_schneider_transcendence_height_3⟩

end derivation_frame_existence

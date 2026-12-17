import Proofs.smooth_fiber_existence
import Proofs.inverse_norm_smooth_class
import Proofs.ackermann_growth_bound_2

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.function_class_and_bijections
open good_triples_height.C approximation_growth_bounds approximation_growth_bounds.P

theorem main_existence_statement_conclusion (weighted_step_sum : analytic_framework_hypotheses) (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (twisted_eval_hom : p_henselian_separation_property) (adj : list_extension_degree_bound) (h_degree_bound_3 : degree_bound_closure_properties_approximation_growth_bounds) (main_parametrization_existence_analytic_parametrization_3 : main_parametrization_existence_analytic_parametrization_2) (ch : arc_relation_property) (complement_mul_mu : strong_lift_property) (nz : nonvanishing_on_set_homogeneous_polynomial_nonvanishing) (coe : coefficient_integral_formula)
    (main_construction_result_analytic_quotient_approximant_construction : analytic_quotient_approximant_construction) (norm_bound_via_real_span : heat_kernel_expansion) (lim : parametric_extension_lemma) : diophantine_approximation_bounds_7.C.main_existence_statement_analytic_covering := fun g r a M b R h_mu_property hb hr => by
  have pair_relation_def : 65536 ≤ R := h_mu_property.tower_one_lower_bound.mono hb
  obtain ⟨I, i_two_ge_one, inv_gamma_mul_eq_one, L, Y, z, s, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := existence_of_covering_family_function_class_and_bijections weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom adj h_degree_bound_3 main_parametrization_existence_analytic_parametrization_3 ch complement_mul_mu nz coe main_construction_result_analytic_quotient_approximant_construction norm_bound_via_real_span lim h_mu_property hb hr
    (B := fast_growing_bounds_algebraic.A 9 R) ((diophantine_approximation_bounds_7.ekR_bound_by_ackermann6 (by omega) (by omega)).trans (diophantine_approximation_bounds_7.ackermann_level_ordering (m := 1) (by norm_num) R))
  exact ⟨I, i_two_ge_one, inv_gamma_mul_eq_one, L, Y, z, s, h1, fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus.property_monotone_in_cardinality h2 (by norm_num), h3, h4, h5,
    fun p hp => reduction_coordinate_height_dichotomy p ⟨hp.1, p, hp, fun i j => by simp⟩, h7⟩

end diophantine_approximation_bounds_7.function_class_and_bijections

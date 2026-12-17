import Proofs.tower_bound_height_approximation
import Proofs.bounded_point_height

set_option autoImplicit false
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
theorem theorem_main_result_level_8 (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (wt : flat_instance_indexed_norm_entropy_fiber) (h0 : quotient_ker_one_minus_sigma_mod_range) (gl_int_to_matrix_R : good_triples_height.main_prop_statement_good_triples_height) (al : spectral_and_dimension_conditions 8) (mod_witness : condition_constant_order_vanishing 8) :
    good_triples_height.main_theorem_implication_chain_good_triples_height :=
  main_result_height_bounds_and_theta_series_approximation_3 G l b.galois_equivariance wt h0 (fun g M lv => ⟨_, _, (gl_int_to_matrix_R g M (lv.mono (by norm_num) le_rfl)).good⟩) al mod_witness (extension_preserving_valuation G l b gl_int_to_matrix_R) (growth_bound_from_function l)
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation

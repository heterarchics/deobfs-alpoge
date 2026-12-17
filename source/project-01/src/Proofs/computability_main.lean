import Proofs.composed_computability_root_height

namespace bounded_height_framework_2.D

theorem computability_main_result {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} {continuous_sum_fderiv_complex_part_sq : ℕ → ℕ → ℕ → ℕ} (hE : computability_of_root_height_bounds_3) (tower_height_base : Computable B)
    (c_in_o : Computable combined_degree_bound_bounded_height_framework) (cc : Computable fun q : ℕ × ℕ × ℕ => continuous_sum_fderiv_complex_part_sq q.1 q.2.1 q.2.2) (hB : finite_type_bound_property B)
    (hO : oracle_property combined_degree_bound_bounded_height_framework) (hF : main_reduction_property_root_height_bounds_3 continuous_sum_fderiv_complex_part_sq) (hA : p_adic_criterion_hypothesis_root_height_bounds_3_2) (hP : multi_ring_hom_criterion) : computable_root_height_bound :=
  ⟨constructed_bound B combined_degree_bound_bounded_height_framework continuous_sum_fderiv_complex_part_sq, hE B combined_degree_bound_bounded_height_framework continuous_sum_fderiv_complex_part_sq tower_height_base c_in_o cc, constructed_bound_satisfies hB hO hF hA hP⟩

end bounded_height_framework_2.D

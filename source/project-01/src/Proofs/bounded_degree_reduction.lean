module
public import Proofs.theta_function_bidegree_pair

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem main_reduction_step_holds : main_reduction_step_gaussian_theta_transformations := by
  intro log_height_rational_bound hdesc g
  obtain ⟨M₀, h_continuous_bound, h⟩ := log_height_rational_bound g
  refine ⟨M₀, h_continuous_bound, fun M hM hdvd τ hτ I b hb hW => ?_⟩
  obtain ⟨A, B, d, e, hA, hB, fiber_product_construction, z, h_fiber_eq, h_final_6⟩ := h M hM hdvd τ hτ I b hb hW
  obtain ⟨A', B', a_prime, ab_second_property, hA', hB', fiber_product_exists, h_partition_4⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB fiber_product_construction z h_fiber_eq h_final_6
  exact ⟨A', B', d, e, a_prime, ab_second_property, hA', hB', fiber_product_exists, z, h_partition_4, h_final_6⟩

end bounded_height_framework_2.gaussian_theta_transformations

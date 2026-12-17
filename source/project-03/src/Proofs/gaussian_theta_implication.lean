module
public import Proofs.theta_transform_local_properties

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

open height_discriminant_degree_bounds

theorem main_implication_instance_gaussian_theta_transformations : main_implication_proposition_height_discriminant_degree_bounds := by
  intro hdesc g M hM h τ hτ I b hb hW
  obtain ⟨A, B, d, e, hA, hB, fiber_product_construction, z, h_fiber_eq, h_final_4⟩ := h τ hτ I b hb hW
  obtain ⟨A', B', a_prime, ab_second_property, hA', hB', fiber_product_exists, h_partition_5⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB fiber_product_construction z h_fiber_eq h_final_4
  exact ⟨A', B', d, e, a_prime, ab_second_property, hA', hB', fiber_product_exists, z, h_partition_5, h_final_4⟩

end bounded_height_framework.gaussian_theta_transformations

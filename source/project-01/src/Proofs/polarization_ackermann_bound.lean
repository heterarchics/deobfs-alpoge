import Proofs.ackermann_composite_bounds
import Proofs.ackermann_iterate_bounds
import Proofs.birational_geometry_bundle
import Proofs.abelian_surface_heights
import Proofs.bounded_height_abelian_variety
import Proofs.height_bounded_good_model
import Proofs.trivial_dual_morphism
import Proofs.adelic_ring_functoriality
import Proofs.valuation_height_assembly

namespace bounded_height_framework_2.recursive_bound_theorems.ackermann_iterate_bounds
open bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

theorem polarization_data_result : polarization_data_polarization_and_intertwining_lift := (ackermann_bound_result integrated_step_function_additivity_ackermann_iterate_bounds_3 birational_geometry_bundle_instance_ackermann_iterate_bounds_3 analytic_at_from_hypothesis ackermann_bound_composite).1

theorem height_bound_via_transfer_ackermann : height_bound_via_transfer_smooth_frame_approximation_height_bounds fun g n d => ack 28 (g + n + d + 5) :=
  (ackermann_bound_result integrated_step_function_additivity_ackermann_iterate_bounds_3 birational_geometry_bundle_instance_ackermann_iterate_bounds_3 analytic_at_from_hypothesis ackermann_bound_composite).2.1

theorem existence_integral_extension_ackermann_28 : existence_of_integral_extension_with_property fun g n d => ack 28 (g + n + d + 5) :=
  (ackermann_bound_result integrated_step_function_additivity_ackermann_iterate_bounds_3 birational_geometry_bundle_instance_ackermann_iterate_bounds_3 analytic_at_from_hypothesis ackermann_bound_composite).2.2

theorem height_bounded_finrank_ackermann_28 : height_bounded_by_finrank_def fun g n d => ack 28 (g + n + d + 5) := fun n K _ A hA S hS m hm =>
  public_main_result_smooth_frame_approximation_height_bounds main_result_instance_smooth_frame_approximation_height_bounds height_compatibility_under_extension_gaussian_theta_transformations_3 base_result _ _ _ m _
    (fun x hx => integrality_range_property_theorem K A x hx.isIntegral) hm (height_bound_via_transfer_ackermann n K A hA S hS m hm)

theorem existence_good_model : integral_generator_norm := fun g => by
  obtain ⟨K, _, A, S, hg, hA, hS⟩ := exists_number_field_with_module_of_dim_g g
  obtain ⟨m, hm, -⟩ := existence_of_bounded_height_element_holds K A hA S hS
  exact ⟨K, ‹_›, A, S, m, hg, hA, hS, hm, fun L _ _ a => functoriality_of_adelic_rings K L a A⟩

end bounded_height_framework_2.recursive_bound_theorems.ackermann_iterate_bounds

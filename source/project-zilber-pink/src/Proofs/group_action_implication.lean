import Proofs.sieve_approximation_implications

namespace bounded_height_framework.E.structure_lt_m.polynomial_function_family.group_action_approximation_implications
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E bounded_height_framework.E.structure_lt_m

theorem main_result_64 : prop_implication_two_to_approximation_group_action := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_eval_property, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits g E hE => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : transformed_process g⁻¹ (transformed_process g Z) = Z := funext fun α => probabilistic_independence_bounds.kernel_distance_bounds.inverse_action_cancellation g (Z α)
  have h_k_exists_3 : good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z (fun α => loc_action g⁻¹ (E α)) p := by
    have := h_eval_property _ (transformed_process g Z) E p hE (fun α => (hL α).loc_action g) g⁻¹
    rwa [one_point_weighted_sum_probabilistic_independence_bounds] at this
  have h_idempotent : (fun α => loc_action g (loc_action g⁻¹ (E α))) = E := funext fun α => by
    simpa using probabilistic_independence_bounds.kernel_distance_bounds.inverse_action_cancellation g⁻¹ (E α)
  have key := hw P hP (fun α => loc_action g⁻¹ (E α)) g h_k_exists_3.1
  rw [h_idempotent] at key
  have h_main_bound_2 : A.field_map P (g • y) = g • A.field_map P y := matroid_structure_entropy_decomposition_determinant_3.restriction_commutes_with_map P g y
  rw [← key, h_main_bound_2, dist_smul]
  exact hT P hP theta_in_nonunits _ h_k_exists_3

theorem secondary_result_2 : prop_implication_three_to_group_action_compatibility := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP theta_in_nonunits E hE => h' P hP theta_in_nonunits g E hE⟩

end bounded_height_framework.E.structure_lt_m.polynomial_function_family.group_action_approximation_implications

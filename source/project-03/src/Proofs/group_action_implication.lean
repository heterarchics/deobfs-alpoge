import Proofs.sieve_approximation_implications

namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.group_action_approximation_implications
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem main_result_83 : prop_implication_two_to_approximation_group_action := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_eval_property, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits g E hE => ?_⟩
  have morphism_evaluation_at_points : transformed_process g⁻¹ (transformed_process g Z) = Z := funext fun α => probabilistic_independence_bounds.kernel_distance_bounds.action_inv_cancel g (Z α)
  have h_k_exists_2 : good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z (fun α => loc_rename g⁻¹ (E α)) p := by
    have := h_eval_property _ (transformed_process g Z) E p hE (fun α => (hL α).loc_rename g) g⁻¹
    rwa [morphism_evaluation_at_points] at this
  have h_idempotent : (fun α => loc_rename g (loc_rename g⁻¹ (E α))) = E := funext fun α => by
    simpa using probabilistic_independence_bounds.kernel_distance_bounds.action_inv_cancel g⁻¹ (E α)
  have key := hw P hP (fun α => loc_rename g⁻¹ (E α)) g h_k_exists_2.1
  rw [h_idempotent] at key
  have h_main_bound_3 : A.res_functorial_map P (g • y) = g • A.res_functorial_map P y := adelic_structure.equivariant_under_to P g y
  rw [← key, h_main_bound_3, dist_smul]
  exact hT P hP theta_in_nonunits _ h_k_exists_2

theorem secondary_result : prop_implication_three_to_group_action_compatibility := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP theta_in_nonunits E hE => h' P hP theta_in_nonunits g E hE⟩

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.group_action_approximation_implications

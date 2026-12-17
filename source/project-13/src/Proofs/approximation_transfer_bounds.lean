import Proofs.sieve_approximation_implications
import Proofs.lift_construction_approximation
import Proofs.orthogonal_pair_projection

namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.approximation_perturbation_stability
open entropy_decomposition_determinant bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem approximation_monotone_increasing_holds : approximation_monotone_in_parameters_sieve_approximation_implications := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP theta_in_nonunits E hE => (h P hP theta_in_nonunits E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem approximation_preserved_under_projection_main : approximation_preserved_under_projection := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.Lift.commutes_with_map_lift_construction_approximation_2]
  exact (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (show entropy_decomposition_determinant.top_val ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
      (h P hP theta_in_nonunits E hE)

theorem approximation_under_configuration_change_main (hV : all_entropy_properties_conjunction_approximation_framework_3) : approximation_under_configuration_change := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, additivity_of_entropy_bound_encoding_approximation_entropy, _, _, _, _, _, closeness_symmetric_encoding_approximation_entropy,
      _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => h P hP theta_in_nonunits E ?_⟩
  have := additivity_of_entropy_bound_encoding_approximation_entropy _ Z' Z E (p - π) π hE (closeness_symmetric_encoding_approximation_entropy Z Z' π hoff)
  rwa [sub_add_cancel] at this

theorem approximation_point_perturbation_holds : approximation_under_target_perturbation := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  have h1 : dist (A.fiber_map_x P y') (A.fiber_map_x P y) ≤ dist y' y := by
    simpa using (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.fiber_map_x P y') (A.fiber_map_x P y) (w P E), h P hP theta_in_nonunits E hE]

theorem approximation_weight_perturbation_holds : approximation_under_weight_perturbation := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  linarith [dist_triangle (A.fiber_map_x P y) (w P E) (w' P E), h P hP theta_in_nonunits E hE, hw P hP E hE.1]

theorem opaque_implication_11_holds : prop_implication_two_to_approximation_monotone := fun _ _ => approximation_monotone_increasing_holds
theorem opaque_implication_12_holds : prop_implication_two_to_approximation_projection := fun _ _ => approximation_preserved_under_projection_main
theorem axioms_hypotheses_imply_size_perturbation : prop_implication_two_to_size_perturbation := fun hV _ => approximation_under_configuration_change_main hV
theorem axioms_hypotheses_imply_point_perturbation : prop_implication_two_to_point_perturbation := fun _ _ => approximation_point_perturbation_holds
theorem axioms_hypotheses_imply_weight_perturbation : prop_implication_two_to_weight_perturbation := fun _ _ => approximation_weight_perturbation_holds

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.approximation_perturbation_stability

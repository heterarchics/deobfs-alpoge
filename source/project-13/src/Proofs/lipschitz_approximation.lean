import Proofs.sieve_approximation_implications

namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.lipschitz_approximation_invariance
open bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem lipschitz_preserves_approximation_bound : lipschitz_approximation_invariance := by
  intro A d n S σ _ _ Z w y e p m f polynomial_expression_quadratic_form_packing_bounds hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP theta_in_nonunits E hE)

theorem implication_prop_b_holds : axioms_hypotheses_imply_lipschitz_invariance := fun _ _ => lipschitz_preserves_approximation_bound

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.lipschitz_approximation_invariance

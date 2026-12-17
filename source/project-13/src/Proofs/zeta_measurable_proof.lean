import Proofs.sieve_approximation_implications

namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.zeta_measurable_implication
open bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem zeta_measurable_proof : zeta_measurable_implication := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.weighted_sum_is_homomorphism P hP).r_equivariance_under_sl2z E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.r_equivariance_under_sl2z E a g hU

theorem opaque_prop_implication_8 : prop_implication_8 := fun _ _ => zeta_measurable_proof

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.zeta_measurable_implication

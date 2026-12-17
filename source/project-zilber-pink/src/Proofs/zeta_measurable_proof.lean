import Proofs.sieve_approximation_implications

namespace bounded_height_framework.E.structure_lt_m.polynomial_function_family.zeta_measurable
open bounded_height_framework.E bounded_height_framework.E.structure_lt_m

theorem zeta_measurable_proof : zeta_measurable := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.property_row_ops_weighted_comb P hP).r_equivariance_under_sl2z E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.r_equivariance_under_sl2z E a g hU

theorem opaque_prop_implication_8 : prop_implication_8 := fun _ _ => zeta_measurable_proof

end bounded_height_framework.E.structure_lt_m.polynomial_function_family.zeta_measurable

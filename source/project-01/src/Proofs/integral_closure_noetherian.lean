module
public import Proofs.integral_closure_properties

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

theorem integral_closure_noetherian_integrally_closed_integral_closure_weighted_homogeneous_2 : integral_closure_noetherian_integrally_closed_integral_closure_weighted_homogeneous_3 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨IsNoetherianRing.of_finite S _, integralClosure.isIntegrallyClosedOfFiniteExtension K,
    integralClosure.isFractionRing_of_finite_extension K L⟩

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

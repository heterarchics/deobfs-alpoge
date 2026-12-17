module
public import Proofs.sl2z_lift_count_modular_norm
public import Proofs.modular_form_vanishing

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane

theorem weighted_norm_namespace_equality :
    valuation_height_bounds_4.weighted_norm_modular_form = UpperHalfPlane.weighted_norm_modular_form :=
  rfl

theorem rho_point_equals_upper_half_plane_rho :
    valuation_height_bounds_4.rho_point = UpperHalfPlane.rho_point :=
  rfl

theorem explicit_constant_equals_upper_half_plane_constant :
    valuation_height_bounds_4.explicit_constant_expression_upper_half_plane = UpperHalfPlane.explicit_constant_expression_upper_half_plane :=
  rfl

theorem liu_zhang_bound_statement_holds : liu_zhang_bound_statement := by
  intro G _ _ red F k T M hF hbdd hk hT hM hequiv h_factorization_11
  rw [weighted_norm_namespace_equality, rho_point_equals_upper_half_plane_rho,
    explicit_constant_equals_upper_half_plane_constant] at *
  exact modular_form_vanishing_bound red F hF hbdd hk hT hM hequiv h_factorization_11

end valuation_height_bounds_4

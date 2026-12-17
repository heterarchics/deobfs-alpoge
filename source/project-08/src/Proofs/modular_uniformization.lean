module
public import Proofs.j_invariant_polynomial_expansion
public import Proofs.taylor_series_algebra_ops
public import Proofs.q_function_asymptotics
public import Proofs.analytic_conjugation
public import Proofs.modular_discriminant_analytic_2

namespace valuation_height_bounds_4

public theorem power_series_uniqueness_valuation_height_bounds_5_4 : power_series_uniqueness_valuation_height_bounds_5_3 :=
  fun _ hj _ _ _ hu h₁ h₂ ↦ formal_group_uniqueness hj hu h₁ h₂

public theorem analytic_to_power_series_lift_valuation_height_bounds_5_3 : analytic_to_power_series_lift_valuation_height_bounds_5_2 :=
  fun _ _ _ hψ h0 h1 h_basis_3 ↦ j_invariant_derivative_taylor_condition hψ h0 h1 h_basis_3

public theorem algebraic_dependence_propagation_valuation_height_bounds_5_3 : algebraic_dependence_propagation_valuation_height_bounds_5_2 :=
  fun _ _ _ hψ h ↦ vanishing_of_polynomial_from_taylor_series_zero hψ h

public theorem j_invariant_algebraic_independence_valuation_height_bounds_5_3 : j_invariant_algebraic_independence_valuation_height_bounds_5_2 :=
  fun _ _ _ _ _ _ _ hp det_bound_divisibility hA h_tau0_nonneg h ↦ modular_poly_vanishes_identically hp det_bound_divisibility hA h_tau0_nonneg h

public theorem monodromy_factorization_existence_valuation_height_bounds_5_3 : monodromy_factorization_existence_valuation_height_bounds_5_2 :=
  fun _ _ _ _ _ _ he hζ hg hg0 hg1 hR r_nonneg hM omega1_relation h_g_le_n_3 h_intro_23 ↦
    analytic_conjugation_factorization he hζ hg hg0 hg1 hR r_nonneg hM omega1_relation h_g_le_n_3 h_intro_23

public theorem local_uniformization_existence_valuation_height_bounds_5_3 : local_uniformization_existence_valuation_height_bounds_5_2 :=
  fun _ _ _ hp hu ↦ main_construction_theorem_valuation_height_bounds_5 hp hu

end valuation_height_bounds_4

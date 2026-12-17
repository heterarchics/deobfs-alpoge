module
public import Proofs.gaussian_theta_height_bound_4
public import Proofs.theta_quotient_local_ring
public import Proofs.gaussian_theta_evaluation_3
public import Proofs.tensor_lift_injectivity
public import Proofs.local_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_4 (hD : derivative_ratios_are_polynomial_gaussian_theta_transformations_3) (hT : transcendence_degree_bound_gaussian_theta_transformations_2)
    (hG : nonvanishing_jacobian_implies_ideal_generation) (left_kernel_of_one_minus_eps : ideal_generation_implies_analytic_structure) (hK : analytic_structure_implies_division_gaussian_theta_transformations_2)
    (hO : division_property_implies_main_result_gaussian_theta_transformations_3) (hAn : extended_ideal_properties) (h_ae_linear : algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2)
    (theta_deriv_indep : jacobian_nonvanishing) : local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2 := by
  refine hO hAn h_ae_linear fun g => ?_
  obtain ⟨M₁, hM₁, h₁⟩ := hG hD hT g
  obtain ⟨M₂, hM₂, h₂⟩ := theta_deriv_indep g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hd τ hτ b z₀ => ?_⟩
  obtain ⟨I, hI⟩ := h₂ M hM ((Dvd.intro_left M₁ rfl).trans hd) τ hτ b z₀ z₀.2
  exact hK hAn g M τ hτ b z₀
    (left_kernel_of_one_minus_eps hAn g M τ hτ b z₀ I hI (h₁ M hM ((Dvd.intro M₂ rfl).trans hd) τ hτ b z₀ I hI))

theorem nonvanishing_gradient_and_nonneg_height (real_valued_module : conditional_result_a)
    (h_conditional_b : conditional_result_b) (hL : height_bound_conjecture_gaussian_theta_transformations_4)
    (hAlg : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM) :
    nonvanishing_gradient_proposition_gaussian_theta_transformations_2 ∧ eventually_nonneg_height_with_primitive_root :=
  ⟨real_valued_module hL main_result_111 main_result_gaussian_theta_transformations_25 local_factor_scaling_theorem hAlg,
    h_conditional_b hL main_result_111 main_result_gaussian_theta_transformations_25 local_factor_scaling_theorem hAlg⟩

end bounded_height_framework_2.gaussian_theta_transformations

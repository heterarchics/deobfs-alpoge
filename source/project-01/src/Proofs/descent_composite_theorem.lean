module
public import Proofs.cyclotomic_conjugacy_bound
public import Proofs.theta_series_construction
public import Proofs.invariant_conjecture_locus

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem main_composite_theorem_gaussian_theta_transformations (h_alt_main_conclusion : alternative_main_conclusion_2) (gaussian_theta_conclusion : main_conclusion_gaussian_theta_transformations_3)
    (h_convergence : main_convergence_prop_gaussian_theta_transformations_3) (h_cond_uniq : conditional_uniqueness)
    (h_galois : galois_equivariance_implies_polynomial_action_gaussian_theta_transformations_2) (hcomp : ∀ g M : ℕ, vanishing_characterization_gaussian_theta_transformations g M)
    (hfin : ∀ g M : ℕ, finite_solution_set_gaussian_theta_transformations g M) (exp_nilpotent_intertiner : ∀ g M : ℕ, monomial_summability g M)
    (h_g_d_c : fourier_uniqueness) (h_det_bound : ∀ g M : ℕ, denominator_bound_property_gaussian_theta_transformations g M)
    (existence_of_differentiable_determinant_function : subfield_span_property) (hmt : ∀ (g M : ℕ) (hM : 0 < M), galois_action_on_evaluation g M hM)
    (hbt : ∀ g M : ℕ, coefficient_extraction_commutes_with_galois g M) :
    (∀ g M : ℕ, coefficients_in_cyclotomic_subfield g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), invariance_under_permuted_automorphism g M hM := by
  have hE : ∀ g M : ℕ, polynomial_summability g M := fun g M => h_convergence g M (hfin g M) (exp_nilpotent_intertiner g M)
  have hU := h_cond_uniq h_g_d_c
  refine ⟨fun g M => h_alt_main_conclusion g M (hcomp g M) (hfin g M) (hE g M) (hU g) (h_det_bound g M) existence_of_differentiable_determinant_function,
    fun g M hM => gaussian_theta_conclusion g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (h_det_bound g M)
      (h_galois g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

theorem existence_of_divisor_with_property (poincare_modular_map : main_period_property_implication)
    (h₁ : kahler_wedge_scaling_identity_gaussian_theta_transformations_2) (h₂ : kahler_wedge_multilinearity_gaussian_theta_transformations_2) (h₃ : period_lattice_generation)
    (h₄ : period_base_change_compatibility) (h₅ : period_nonvanishing_injection) (h₆ : period_matrix_integral_property)
    (h₇ : period_matrix_divisibility_property) (hχ : nonvanishing_on_divisible_level)
    (hU : uniform_divisibility_conjecture) :
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ period_integral_bound g M hM N₁ := by
  intro g
  obtain ⟨M₁, hM₁, hU'⟩ := hU g
  refine ⟨4 * M₁, by positivity, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, hN₁, hu⟩ := hU' M hM (Dvd.dvd.trans ⟨4, by ring⟩ hdvd)
  exact ⟨N₁, hN₁, poincare_modular_map h₁ h₂ h₃ h₄ h₅ h₆ h₇ hχ g M hM N₁ (Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd) hu⟩

theorem main_result_with_descent_concludes_existence (poincare_modular_map : main_reduction_step_gaussian_theta_transformations)
    (h_gauss_theta : main_theorem_conditional_gaussian_theta_transformations)
    (hF : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → monic_polynomial_annihilation_property_gaussian_theta_transformations g M)
    (h₁ : invariant_equality_conjecture) (h₂ : invariant_continuity_conjecture)
    (h₃ : geometric_construction_conjecture) (h₄ : rational_function_representation_conjecture) (h₅ : denominator_clearing_conjecture_gaussian_theta_transformations)
    (h₆ : ideal_primality_conjecture) (h₇ : nonvanishing_of_sigma_function_gaussian_theta_transformations_3) (h₈ : extended_ideal_properties)
    (h₉ : locus_density_conjecture) (h₁₀ : nonvanishing_on_divisible_level)
    (hdesc : ∀ g M : ℕ, coefficient_restriction_property g M) : existence_with_coefficient_restriction :=
  poincare_modular_map (h_gauss_theta hF h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀) hdesc

end bounded_height_framework_2.gaussian_theta_transformations

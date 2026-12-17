module
public import Proofs.bounded_freeness_existence
public import Proofs.theta_function_analyticity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

def nonvanishing_gradient_proposition_gaussian_theta_transformations_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∀ w, m.global_height_at_place w ≠ ⊥

def bounded_real_part_conjecture : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∃ h : ℝ, m.adjusted_height = (h : EReal)

def bounded_real_part_sufficient_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g),
    m.analytic_extension_into_cone → (∀ w, m.global_height_at_place w ≠ ⊥) →
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.global_height_at_place w ≤ (local_height_contribution_gaussian_theta_transformations w w c : EReal)) →
    (Function.support m.global_height_at_place).Finite → ∃ h : ℝ, m.adjusted_height = (h : EReal)

theorem bounded_real_part_from_hypotheses (hB : uniform_bound_and_finite_support) (real_valued_module : nonvanishing_gradient_proposition_gaussian_theta_transformations_2)
    (hH : bounded_real_part_sufficient_gaussian_theta_transformations_2) : bounded_real_part_conjecture := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hB g
  obtain ⟨M₂, hM₂, hC⟩ := real_valued_module g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  obtain ⟨hc, hfin⟩ := hA M hM d₁ τ hτ L i y hy hζ hD F ρ hρ m hm
  exact hH g L _ m hm (hC M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm) hc hfin

theorem bounded_real_part_full_derivation (theta_nonvanishing : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) (h₃ : lattice_implies_arithmetic_nonvanishing_gaussian_theta_transformations_3)
    (h₄ : nonvanishing_implies_bounded_ratios) (h₆ : nonvanishing_and_expansion_imply_representability) (h₇ : main_implication_chain_gaussian_theta_transformations_3)
    (h₈ : ∀ g, @implies_gaussian_theta_transformations_2 g) (h₉ : ∀ g, @implies_height_upper_bound g) (hAn : extended_ideal_properties)
    (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null) (theta_deriv_indep : jacobian_nonvanishing) (poly_span_vanishing : polynomial_span_of_ideal_vanishing)
    (h_ae_linear : algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2) (h_local_analytic_frac : local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2) (h_density_property : constant_wronskian)
    (h_imp_zero_set : ax_lindemann_weierstrass_imp_zero_set_and_aeval) (h_aeval_spanning : ax_lindemann_weierstrass_imp_aeval_and_spanning) (h_main_chain_theta : main_chain_to_gaussian_theta_transformations)
    (h_chain_to_local_adjoin : chain_to_local_and_global_adjoin) (h_extra_57 : chain_to_gaussian_theta_transformations_2)
    (gaussian_theta_chain : chain_to_gaussian_theta_transformations_3) (theta_span_submodule_2 : partition_of_unity_implies_differential_form_expansion_gaussian_theta_transformations_2)
    (h_last_component_16 : eventually_nonneg_height_with_primitive_root) (h₁₁ : ∀ g, @bounded_and_nonneg_implies_finite_support g)
    (real_valued_module : nonvanishing_gradient_proposition_gaussian_theta_transformations_2) (hH : bounded_real_part_sufficient_gaussian_theta_transformations_2) : bounded_real_part_conjecture :=
  bounded_real_part_from_hypotheses
    (secondary_existence_under_hypotheses
      (main_existence_under_hypotheses_gaussian_theta_transformations theta_nonvanishing h₃ h₄
        (main_ax_lindemann_weierstrass_theorem theta_nonvanishing hAn h_zero_monomial theta_deriv_indep poly_span_vanishing h_ae_linear h_local_analytic_frac h_density_property h_imp_zero_set h_aeval_spanning
          h_main_chain_theta h_chain_to_local_adjoin h_extra_57 gaussian_theta_chain theta_span_submodule_2) h₆ h₇ h₈ h₉)
      h_last_component_16 h₁₁)
    real_valued_module hH

end bounded_height_framework_2.gaussian_theta_transformations

module
public import Proofs.invariant_height_extensions
public import Proofs.ring_hom_extension_2
public import Proofs.canonical_heights_scalar
public import Proofs.subalgebra_fraction_ring
public import Proofs.transcendence_basis_valuation_3
public import Proofs.finite_place_product_formula
public import Proofs.kahler_exterior_power_map
public import Proofs.smul_coeff_scaling
public import Proofs.valuation_subring_bounds
public import Proofs.poly_zero_set_measure
public import Proofs.adelic_degree_formula
public import Proofs.embedding_norm_product
public import Proofs.gaussian_theta_summability_2
public import Proofs.theta_series_nonvanishing
public import Proofs.gaussian_theta_homogeneous
public import Proofs.gaussian_theta_differentiability

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain MvPolynomial

theorem evaluation_ideal_is_prime_gaussian_theta_transformations_4 : ideal_is_prime_gaussian_theta_transformations_4 :=
  prop_imp_differentiability_to_ideal_prime_gaussian_theta_transformations_3 differentiability_of_periodic_function_holds

theorem homogeneous_components_belong_to_ideal : homogeneous_component_in_ideal_gaussian_theta_transformations_2 :=
  homogeneous_component_in_ideal_gaussian_theta_transformations_3

theorem zero_monomial_not_in_ideal_gaussian_theta_transformations_3 : zero_monomial_not_in_ideal_gaussian_theta_transformations_4 :=
  zero_monomial_not_in_ideal_gaussian_theta_transformations_2

theorem existence_field_extension_gaussian_theta_transformations {g : ℕ} (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
      kernel_equals_evaluation_ideal L i τ M F ρ :=
  existence_of_field_extension_with_morphism evaluation_ideal_is_prime_gaussian_theta_transformations_4 M L i τ hτ

theorem scalar_tower_height_one_construction_nonempty : scalar_tower_height_one_nonempty :=
  valuation_subring_implies_scalar_tower_height main_theorem_20

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem scalar_mul_preserves_underlying_map (hs : smul_finite_val_shift) (m : transcendence_basis_data_gaussian_theta_transformations L K g) (c : L) (hc : c ≠ 0)
    (hfin : (Function.support m.global_height_at_place).Finite)
    (complex_sign_to_zmod2 : ∀ w, m.global_height_at_place w ≠ ⊤ ∧ m.global_height_at_place w ≠ ⊥) (hreg : m.analytic_extension_into_cone) :
    (m.smul c hc).adjusted_height = m.adjusted_height :=
  smul_preserves_invariant adelic_degree_formula_main_theorem sum_log_embeddings_equals_log_norm_main
    height_one_spectrum_product_formula main_result_holds_2 hs m c hc hfin complex_sign_to_zmod2 hreg

theorem equivalence_implies_equal_underlying_map (hc : equivalence_implies_archimedean_val_equality) (m m' : transcendence_basis_data_gaussian_theta_transformations L K g)
    (h_c_prime_4 : m.same_exterior_form m') : m.adjusted_height = m'.adjusted_height :=
  equivalent_elements_have_same_invariant main_result_136 common_ring_existence_holds
    (main_result_prop_c_implies_prop_d zero_set_of_nonzero_polynomial_has_measure_zero) hc m m' h_c_prime_4

end transcendence_basis_data_gaussian_theta_transformations

theorem existence_of_specialization_field (hR : existence_of_module_with_property) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
        proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
          kernel_equals_evaluation_ideal L i τ M F ρ ∧ ∃ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone :=
  existence_of_bound_and_regular_element evaluation_ideal_is_prime_gaussian_theta_transformations_4 hR g

end bounded_height_framework_2.gaussian_theta_transformations

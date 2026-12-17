module
public import Proofs.galois_degree_discriminant_bound
public import Proofs.invariant_conjecture_locus
public import Proofs.gaussian_theta_continuity
public import Proofs.theta_modular_convergence
public import Proofs.symplectic_theta_determinant_2
public import Proofs.gaussian_theta_transformations_9
public import Proofs.symplectic_theta_conjecture
public import Proofs.theta_series_nonvanishing_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

open MvPolynomial Matrix

def local_invertibility_condition (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : upper_triangle_indices g → ℂ, ‖t‖ < ε → symmetric_positive_definite_complex_matrix (tau_deformation_by_basis τ t)) ∧
    ContDiffOn ℂ 1 (deformation_map_gaussian_theta_transformations M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
    Function.Injective (fderiv ℂ (deformation_map_gaussian_theta_transformations M τ) (0, z₀, 1, 1))

def zero_locus_image_containment (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
    ∀ U ∈ nhds ((0, z₀, 1, 1) : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
      ∃ O ∈ nhds (theta_function_gaussian_theta_transformations_2 M τ z₀),
        zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) ∩ O ⊆ deformation_map_gaussian_theta_transformations M τ '' U

def compact_factorization_property (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
    ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
      (∀ p ∈ K, symmetric_positive_definite_complex_matrix p.1) ∧ ∃ O ∈ nhds (theta_function_gaussian_theta_transformations_2 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), symmetric_positive_definite_complex_matrix τ' →
          sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r ∈ O →
          ∃ p ∈ K, sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2 = sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r

def continuous_deformation_property (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
    ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, symmetric_positive_definite_complex_matrix p.1 →
      sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2 = theta_function_gaussian_theta_transformations_2 M τ z₀ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, symmetric_positive_definite_complex_matrix q.1 →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), symmetric_positive_definite_complex_matrix τ'' ∧
          sum_elim_linear_map_gaussian_theta_transformations_3 M τ'' z' s' r' = sum_elim_linear_map_gaussian_theta_transformations_3 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def uniform_decay_bound (g : ℕ) (c : ℝ) (M₁ : ℕ) : Prop :=
  ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      (∃ c' : derivation_rank_kernel_structure g M, δ ≤ ‖theta_series_zero_linear_term M τ c'‖) ∧
      (∀ c' : derivation_rank_kernel_structure g M, ‖theta_series_zero_linear_term M τ c'‖ ≤ C) ∧
      ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
        ‖eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def level_preserving_correspondence (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
      (∀ p q, theta_proportional_gaussian_theta_transformations_3 N τ τ' (combined_index_map τ M p q) (combined_index_map τ' M p q)) →
        ∀ z, ∃ z', theta_proportional_gaussian_theta_transformations_3 N τ τ' z z'

def theta_transform_transformation_law (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n (M * N) γ → ∃ ε : derivation_rank_kernel_structure g M → ℂ,
        (∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c') ∧
        ∀ τ, symmetric_positive_definite_complex_matrix τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A *ᵥ z) c = h z * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def continuous_theta_transform_law (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n (M * N) γ →
      ∃ (ε : derivation_rank_kernel_structure g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | symmetric_positive_definite_complex_matrix τ} ∧
        ContinuousOn h {x | symmetric_positive_definite_complex_matrix x.1} ∧
        ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def automorphy_factor_determinant_identity (g K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A *ᵥ z) c = h z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) →
            h 0 ^ 2 * A.det = 1

def main_implication_proposition_height_discriminant_degree_bounds : Prop :=
  (∀ g M : ℕ, coefficient_restriction_property g M) →
    ∀ g M : ℕ, 0 < M → bounded_coefficient_polynomial_existence g M → ring_coefficient_polynomial_existence g M

def divisibility_implication_chain : Prop :=
  (∀ (g M : ℕ) (hM : 0 < M), automorphism_evaluation_identity g M hM) → module_coefficient_realization_with_denominator → ae_constant_evaluation_identity →
    transcendence_basis_existence_from_ideal → nonvanishing_of_sigma_function_gaussian_theta_transformations_3 → root_of_unity_in_embedding_range_gaussian_theta_transformations_3 → galois_embedding_factorization_gaussian_theta_transformations_3 →
    embedding_extension_exists_gaussian_theta_transformations_3 → nonvanishing_on_divisible_level →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → ring_coefficient_polynomial_existence g M → ideal_containment_property_gaussian_theta_transformations g M →
      index_map_existence g M → twisted_period_function_convergence g M hM

def regularity_implies_property_proposition : Prop :=
  nonvanishing_on_divisible_level → ideal_primality_conjecture → local_analytic_isomorphism_statement →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → local_invertibility_condition g M → zero_locus_image_containment g M →
      nonvanishing_polynomial_existence_height_discriminant_degree_bounds g M

def local_invertibility_from_hypothesis_proposition : Prop :=
  local_smoothness_prop → ∀ g M : ℕ, 0 < M → frame_existence_height_discriminant_degree_bounds g M →
    index_map_existence g M → local_invertibility_condition g M

def conjecture_a : Prop :=
  nonvanishing_on_divisible_level → ∀ g M : ℕ, 0 < M → 4 ∣ M → zero_locus_membership_height_discriminant_degree_bounds g M →
    approximation_near_reference g M → zero_locus_image_containment g M

def conjecture_b : Prop :=
  continuous_on_nonvanishing_set → ∀ g M : ℕ, 0 < M → compact_factorization_property g M →
    continuous_deformation_property g M → approximation_near_reference g M

def conjecture_c : Prop :=
  continuous_on_nonvanishing_set → theta_transformation_property_gaussian_theta_transformations_2 → theta_nonvanishing_gaussian_theta_transformations_5 →
    ∀ (g : ℕ) (c : ℝ), 0 < c → symplectic_reduction_property g c → ∀ M₁ : ℕ, uniform_decay_bound g c M₁ →
      ∀ M : ℕ, 0 < M → 4 ∣ M → M₁ ≤ M → compact_factorization_property g M

def conjecture_d : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_3 → existence_differentiable_theta_correspondence → continuous_theta_map_quasi_periodicity → periodic_differentiable_is_affine → theta_proportional_implies_lattice_shift →
    affine_theta_implies_symplectic → theta_constant_nonvanishing_reduction →
    ∀ g K K₂ : ℕ, 0 < K → 0 < K₂ → level_preserving_correspondence g 2 K →
      continuous_theta_transform_law g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → continuous_deformation_property g M

def conjecture_e : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_3 → existence_differentiable_theta_correspondence → continuous_theta_map_quasi_periodicity → periodic_differentiable_is_affine → theta_proportional_implies_lattice_shift →
    affine_theta_implies_symplectic → theta_constant_nonvanishing_reduction → theta_nonvanishing_gaussian_theta_transformations_4 →
    ∀ g K₁ K₂ K₃ : ℕ, 0 < K₁ → 0 < K₂ → 0 < K₃ → level_preserving_correspondence g 2 K₁ →
      theta_transform_transformation_law g 2 K₂ → automorphy_factor_determinant_identity g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → invariant_scaling_equality g M

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

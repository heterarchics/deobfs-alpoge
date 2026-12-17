module
public import Proofs.galois_degree_discriminant_bound
public import Proofs.period_matrix_continuity
public import Proofs.jacobian_vanishing_ideal
public import Proofs.symplectic_theta_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

open MvPolynomial Matrix

def invariant_scaling_equality (g M : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
    (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), symmetric_positive_definite_complex_matrix τ₁ → symmetric_positive_definite_complex_matrix τ₂ →
    sum_elim_linear_map_gaussian_theta_transformations_3 M τ₁ z₁ s₁ t₁ = sum_elim_linear_map_gaussian_theta_transformations_3 M τ₂ z₂ s₂ t₂ →
    s₁ ^ 2 * t₁ ^ (g + 1) * extended_jacobian_determinant M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * extended_jacobian_determinant M τ₂ z₂ I

def continuity_on_domain (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → derivation_rank_kernel_structure g M, ContinuousOn (weighted_invariant_function M I) (restricted_zero_locus_set g M)

def nonvanishing_polynomial_existence_height_discriminant_degree_bounds (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
    ∃ (d : ℕ) (𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) d)
      (h : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ),
      𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_gaussian_theta_transformations_2 g M) h ∧
      (∀ x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M), eval x h ≠ 0 → x ∈ restricted_zero_locus_set g M) ∧
      eval (𝒢.coord_change_map (theta_function_gaussian_theta_transformations_2 M τ z₀)) 𝒢.field_sum_sq_bound ≠ 0

def bounded_coefficient_polynomial_existence (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M),
      theta_series_zero_linear_term M τ b ≠ 0 → (∃ z, extended_jacobian_determinant M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (d e : ℕ),
        bidegree A d e ∧ bidegree B d e ∧ functional_equation_condition M I b A B ∧
          ∃ z, eval (theta_function_gaussian_theta_transformations_2 M τ z) B ≠ 0 ∧ extended_jacobian_determinant M τ z I ≠ 0

def ring_coefficient_polynomial_existence (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M),
      theta_series_zero_linear_term M τ b ≠ 0 → (∃ z, extended_jacobian_determinant M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ cyclotomic_subfield M) ∧ (∀ m, B.coeff m ∈ cyclotomic_subfield M) ∧
        bidegree A d e ∧ bidegree B d e ∧ functional_equation_condition M I b A B ∧
          ∃ z, eval (theta_function_gaussian_theta_transformations_2 M τ z) B ≠ 0 ∧ extended_jacobian_determinant M τ z I ≠ 0

def zero_locus_membership_height_discriminant_degree_bounds (g M : ℕ) : Prop :=
  ∀ x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M),
    (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
      eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
    (∃ c : derivation_rank_kernel_structure g M, x (Sum.inr c) ≠ 0) → x ∈ parametric_solution_set g M

def approximation_near_reference (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (theta_function_gaussian_theta_transformations_2 M τ z₀),
      ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), symmetric_positive_definite_complex_matrix τ' →
        sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r ∈ O →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), symmetric_positive_definite_complex_matrix τ'' ∧
          sum_elim_linear_map_gaussian_theta_transformations_3 M τ'' z' s' r' = sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def frame_existence_height_discriminant_degree_bounds (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0

def index_map_existence (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → derivation_rank_kernel_structure g M, extended_jacobian_determinant M τ z I ≠ 0

def symplectic_reduction_property (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, imaginary_part_lower_bound_condition c (fractional_linear_transformation γ τ)

def positive_sequence_with_symplectic_property_height_discriminant_degree_bounds (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ symplectic_reduction_property g (c g)

def divisibility_bound_property (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → 0 < N g M ∧ weighted_homogeneous_annihilator_condition g M (N g M)

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

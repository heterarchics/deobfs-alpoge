module
public import Proofs.theta_transform_local_properties
public import Proofs.theta_uniform_bounds
public import Proofs.spectral_decay_closure
public import Proofs.gaussian_theta_lattice_bound
public import Proofs.symplectic_generating_forms
public import Proofs.theta_transformation_determinant
public import Proofs.congruence_lattice_membership
public import Proofs.gaussian_theta_transformations_9

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex height_discriminant_degree_bounds

def ceiling_function_nat (g : ℕ) : ℕ :=
  gaussian_theta_lattice_bound.sum_abs_finset g (capped_threshold_value g)

def bounded_ceiling_implies_nonvanishing_solution_gaussian_theta_transformations_2 : Prop :=
  ∀ g M : ℕ, ceiling_function_nat g ≤ M → nonvanishing_theta_solution_existence g (capped_threshold_value g) M

def doubling_implies_continuous_theta_transform_gaussian_theta_transformations_2 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → continuous_theta_transform_law g N (2 * N)

def automorphy_factor_determinant_identity_at_twelve : Prop :=
  ∀ g : ℕ, automorphy_factor_determinant_identity g 12

def real_bound_implies_nonvanishing_solution : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, gaussian_theta_lattice_bound.sum_abs_finset g c ≤ M →
    nonvanishing_theta_solution_existence g c M

def theta_transformation_law_gaussian_theta_transformations_6 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∀ M : ℕ, 0 < M → 2 * N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n (M * N) γ → ∃ ε : derivation_rank_kernel_structure g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c') ∧
        ∀ τ, symmetric_positive_definite_complex_matrix τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
          theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z) c =
            s * Complex.exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
              (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def theta_implies_doubling : Prop :=
  theta_transformation_law_gaussian_theta_transformations_6 → doubling_implies_continuous_theta_transform_gaussian_theta_transformations_2

def automorphic_factor_uniqueness : Prop :=
  ∀ g M : ℕ, 0 < M → 6 ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A *ᵥ z) c = h z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) →
            IsUnit (denominator_block γ τ).det ∧ A = (denominator_block γ τ)⁻¹ᵀ

def implication_chain_1 : Prop :=
  even_congruence_implies_lattice_membership → theta_nonvanishing_gaussian_theta_transformations_5 → automorphic_factor_uniqueness

def level_four_symplectic_theta_existence : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    congruent_identity_mod_n 4 γ → ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ,
      theta_transformation_property_gaussian_theta_transformations_3 γ τ s ∧ s ^ 2 = (denominator_block γ τ).det

def implication_chain_to_level_four : Prop :=
  level_two_theta_multiplier → theta_multiplier_cocycle → symplectic_generated_by_forms_gaussian_theta_transformations_2 →
    metaplectic_lift_existence_gaussian_theta_transformations_2 → symmetric_matrix_periodicity_property →
      unit_determinant_periodicity_property → level_four_symplectic_theta_existence

def theta_constant_identity_level_four : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    congruent_identity_mod_n 4 γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin g → ℂ,
      theta_series_sum_gaussian_theta_transformations_2 (numerator_block γ τ) 0 0 ((denominator_block γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
        (denominator_block γ τ).det *
          Complex.exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
            (denominator_block γ τ)⁻¹ᵀ) *ᵥ z)) *
          theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z ^ 2

def implication_chain_theta_identity : Prop :=
  level_two_theta_multiplier → level_four_symplectic_theta_existence → theta_constant_identity_level_four

def theta_function_identity_consequence : Prop :=
  automorphic_factor_uniqueness → theta_constant_identity_level_four →
    ∀ g M : ℕ, 0 < M → 12 ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        congruent_identity_mod_n M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
          ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
            (∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A *ᵥ z) c =
              h z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) →
              h 0 ^ 2 = (denominator_block γ τ).det

end bounded_height_framework_2.gaussian_theta_transformations

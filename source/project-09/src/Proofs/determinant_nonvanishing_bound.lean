module
public import Proofs.determinant_height_bound_property
public import Proofs.northcott_roth_height

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

def linear_combination_preservation_sigma_ideal_homogeneous_decomposition : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j, trivial_square_zero_spec ρ z (y j)) →
    ∀ j, trivial_square_zero_spec ρ z (∑ k, G j k • y k + c j • z)

def nonvanishing_determinant_existence_sigma_ideal_homogeneous_decomposition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (g : MvPolynomial (Fin (r + 1)) F) (s : auxiliary_polynomial_data_height_bound_growth_functions ρ), s.auxiliary_system_proves_collinearity g → ∀ n : ℕ, 0 < n →
    ∃ (N₀ D : ℕ) (τ : Fin D → Fin n → ℤ), 0 < D ∧ separation_property_sigma_ideal_homogeneous_decomposition F τ (N₀ + (2 * N₀ + 1) * s.m) ∧
      ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, trivial_square_zero_spec ρ z (y j)) →
        eval z g ≠ 0 → z b ≠ 0 → wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0 →
        ∃ if_then_pick : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1)),
          (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (eval_sigma_entry s z y b) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).det ≠ 0

def hypotheses_for_determinant_existence : Prop :=
  radical_membership_property → effective_nullstellensatz_sigma_ideal_homogeneous_decomposition → homogeneity_property_sigma_ideal_homogeneous_decomposition → homogeneous_linear_system_property → homogeneous_decomposition_property_sigma_ideal_homogeneous_decomposition_2 → tau_existence_for_degree → noether_omission_property →
    nonvanishing_determinant_existence_sigma_ideal_homogeneous_decomposition

def auxiliary_inequality_statement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (n N₀ D : ℕ) (τ : Fin D → Fin n → ℤ),
    separation_property_sigma_ideal_homogeneous_decomposition F τ (N₀ + (2 * N₀ + 1) * s.m) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ) (z : Fin (r + 1) → F)
    (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (if_then_pick : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, trivial_square_zero_spec ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0 →
      v (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (eval_sigma_entry s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).det ^ n *
          v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
        (Λ * product_max_coeff_bound s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
          (⨆ I, v (wronskian_determinant_effective_nullstellensatz_projective z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) ∧
      (IsNonarchimedean v →
        v (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (eval_sigma_entry s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).det ^ n *
            v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
          (product_max_coeff_bound s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
            (⨆ I, v (wronskian_determinant_effective_nullstellensatz_projective z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D))

def hypotheses_for_absolute_value_bound : Prop :=
  cramer_rule_determinant → linear_combination_preservation_sigma_ideal_homogeneous_decomposition → linear_change_of_variables_compat → homogeneity_property_sigma_ideal_homogeneous_decomposition → homogeneous_linear_system_property → determinant_transformation_law_sigma_ideal_homogeneous_decomposition_3 → general_determinant_power_formula →
    log_derivative_and_kernel_bounds → auxiliary_inequality_statement

def hypotheses_for_main_result : Prop :=
  nonvanishing_determinant_existence_sigma_ideal_homogeneous_decomposition → auxiliary_inequality_statement → height_sum_bound → admissible_weight_property → determinant_height_lower_bound

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

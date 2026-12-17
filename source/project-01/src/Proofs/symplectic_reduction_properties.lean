module
public import Proofs.gaussian_theta_transforms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

def eventual_frame_membership_property : Prop :=
  ∀ g : ℕ, ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ F : (Fin g → ℂ) → ℂ, modular_form_transformation_property (a + b) τ F → F ∈ dual_submodule_dual_submodule_span a b τ

def zero_locus_covering_property : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (vanishing_ideal_of_tau_set g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧ eval x (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
        x ∈ tau_eigenvalue_span g M

def nonvanishing_on_divisible_level : Prop :=
  ∀ g M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧ eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T) ≠ 0

def frame_nonvanishing_property_gaussian_theta_transformations_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0

def symplectic_action_well_definedness : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      IsUnit (lower_block_linear_action γ τ).det ∧ symmetric_positive_definite_complex_matrix (fractional_linear_transformation γ τ) ∧
        ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
          fractional_linear_transformation (γ' * γ) τ = fractional_linear_transformation γ' (fractional_linear_transformation γ τ)

def positive_definite_integer_reduction_bound_gaussian_theta_transformations_2 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
      ((fractional_linear_transformation γ' τ).map Complex.im).det ≤ ((fractional_linear_transformation γ τ).map Complex.im).det

def symplectic_uniform_bound_property : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, imaginary_part_lower_bound_condition c (fractional_linear_transformation γ τ)

def main_theorem_conjunction_gaussian_theta_transformations : Prop :=
  symplectic_action_well_definedness → positive_definite_integer_reduction_bound_gaussian_theta_transformations_2 → symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2 → symplectic_uniform_bound_property

def theta_spanning_property_gaussian_theta_transformations_2 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → symmetric_positive_definite_complex_matrix τ →
    ∀ u : Fin g → ℤ, modular_form_transformation_property a τ (theta_series_sum_gaussian_theta_transformations_3 a τ u)

def theta_span_submodule : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → symmetric_positive_definite_complex_matrix τ →
    ∀ f : (Fin g → ℂ) → ℂ, modular_form_transformation_property a τ f → f ∈ Submodule.span ℂ (Set.range (theta_series_sum_gaussian_theta_transformations_3 a τ))

def theta_product_formula_gaussian_theta_transformations : Prop :=
  ∀ (g a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → 0 < b → symmetric_positive_definite_complex_matrix τ →
    ∀ (u v : Fin g → ℤ) (z : Fin g → ℂ),
      theta_series_sum_gaussian_theta_transformations_3 a τ u z * theta_series_sum_gaussian_theta_transformations_3 b τ v z =
        ∑' d : Fin g → ℤ, mixed_theta_factor a b τ u v d * theta_series_sum_gaussian_theta_transformations_3 (a + b) τ (u + v + (a : ℤ) • d) z

def theta_summability_bound : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    imaginary_part_lower_bound_condition c τ → ∀ κ : ℝ, K ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def theta_decomposition_eventually : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      ∀ F : (Fin g → ℂ) → ℂ, modular_form_transformation_property (a + b) τ F → F ∈ dual_submodule_dual_submodule_span a b τ

def intermediate_main_goal : Prop :=
  theta_spanning_property_gaussian_theta_transformations_2 → theta_span_submodule → theta_product_formula_gaussian_theta_transformations → theta_summability_bound → theta_decomposition_eventually

def symplectic_transformation_theta : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ), IsUnit A.det ∧
        ∀ a : ℕ, 0 < a → ∀ f : (Fin g → ℂ) → ℂ,
          modular_form_transformation_property a (fractional_linear_transformation γ τ) f ↔
            modular_form_transformation_property a τ (fun z => exp (a * q z) * f (A *ᵥ z + ε))

def final_assembly_gaussian_theta_transformations : Prop :=
  symplectic_action_well_definedness → symplectic_uniform_bound_property → theta_decomposition_eventually → symplectic_transformation_theta →
    eventual_frame_membership_property

end bounded_height_framework_2.gaussian_theta_transformations

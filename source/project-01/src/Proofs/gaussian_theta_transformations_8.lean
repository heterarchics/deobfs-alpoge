module
public import Proofs.theta_series_analyticity_4
public import Proofs.gaussian_theta_summability_3
public import Proofs.symplectic_reduction_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def theta_series_with_shift_gaussian_theta_transformations_2 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)))

def combined_theta_on_sum_type (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ :=
  Sum.elim (theta_series_zero_linear_term M τ) (extended_frame_determinant M τ)

def multiplicity_on_sum_type (g M : ℕ) : derivation_rank_kernel_structure g M ⊕ Frame g M → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => dimension_formula_g g)

def gaussian_integral_formula_gaussian_theta_transformations : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ))))

def theta_poisson_summation_gaussian_theta_transformations : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∀ α β : Fin g → ℝ,
    theta_series_with_shift_gaussian_theta_transformations_2 τ α β = ∑' m : Fin g → ℤ, ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))

def theta_modular_transformation_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ α β : Fin g → ℝ, theta_series_with_shift_gaussian_theta_transformations_2 (-τ⁻¹) α β =
      h * exp (2 * Real.pi * I * (α ⬝ᵥ β : ℝ)) * theta_series_with_shift_gaussian_theta_transformations_2 τ β (-α)

def theta_shift_by_integer_matrix : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm →
    ∀ α β : Fin g → ℝ, theta_series_with_shift_gaussian_theta_transformations_2 (τ + B.map (Int.cast : ℤ → ℂ)) α β =
      exp (-(Real.pi * I * ((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ) +
          (α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))) *
        theta_series_with_shift_gaussian_theta_transformations_2 τ α (β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2)

def theta_modular_transform_under_integer_gaussian_theta_transformations_3 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∀ U : Matrix (Fin g) (Fin g) ℤ,
    IsUnit U.det → ∀ α β : Fin g → ℝ,
      theta_series_with_shift_gaussian_theta_transformations_2 (U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ) α β =
        theta_series_with_shift_gaussian_theta_transformations_2 τ ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ α) ((U.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ β)

def theta_quasi_periodicity_and_lattice_sum : Prop :=
  ∀ g : ℕ, (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (k : Fin g → ℤ),
      theta_series_with_shift_gaussian_theta_transformations_2 τ (α + fun j => (k j : ℝ)) β = theta_series_with_shift_gaussian_theta_transformations_2 τ α β ∧
        theta_series_with_shift_gaussian_theta_transformations_2 τ α (β + fun j => (k j : ℝ)) =
          exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * theta_series_with_shift_gaussian_theta_transformations_2 τ α β) ∧
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ), theta_series_with_shift_gaussian_theta_transformations_2 τ (-α) (-β) = theta_series_with_shift_gaussian_theta_transformations_2 τ α β) ∧
    ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M),
      theta_series_zero_linear_term M τ c =
        theta_series_with_shift_gaussian_theta_transformations_2 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M)

def symplectic_group_generated_by_three_types : Prop :=
  ∀ g : ℕ, Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} = ⊤

def theta_transforms_under_symplectic_action_gaussian_theta_transformations_3 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∃ h : ℂ, h ^ 2 = (lower_block_linear_action γ τ).det ∧
          ∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c)

def theta_frame_transform_under_symplectic_gaussian_theta_transformations_3 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∃ h : ℂ, h ^ 2 = (lower_block_linear_action γ τ).det ∧
          (∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c)) ∧
          ∀ f : Frame g M, extended_frame_determinant M (fractional_linear_transformation γ τ) f =
            h ^ dimension_formula_g g * (∏ s, ζ (f s)) * extended_frame_determinant M τ (fun s => σ (f s))

def theta_transform_under_symmetric_shift : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        symmetric_positive_definite_complex_matrix (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧ ∀ c : derivation_rank_kernel_structure g M,
          theta_series_zero_linear_term M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c = κ * theta_series_zero_linear_term M τ c

def theta_frame_transform_under_symmetric_shift : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        symmetric_positive_definite_complex_matrix (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
          (∀ c : derivation_rank_kernel_structure g M,
            theta_series_zero_linear_term M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c =
              κ * theta_series_zero_linear_term M τ c) ∧
          ∀ f : Frame g M, extended_frame_determinant M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) f =
            κ ^ dimension_formula_g g * extended_frame_determinant M τ f

def weighted_homogeneous_components_vanish : Prop :=
  ∀ g M : ℕ, 1 ≤ g → 2 ∣ M → 0 < M → ∀ G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ,
    (∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (combined_theta_on_sum_type M τ) G = 0) →
      ∀ m τ, symmetric_positive_definite_complex_matrix τ →
        aeval (combined_theta_on_sum_type M τ) (weightedHomogeneousComponent (multiplicity_on_sum_type g M) m G) = 0

def theta_nonvanishing_gaussian_theta_transformations_3 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∃ c : derivation_rank_kernel_structure g M, theta_series_zero_linear_term M τ c ≠ 0

def theta_frame_growth_bound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ K : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ f : Frame g M,
      ∃ c : derivation_rank_kernel_structure g M, ‖extended_frame_determinant M τ f‖ ≤ K * ‖theta_series_zero_linear_term M τ c‖ ^ dimension_formula_g g

def main_theorem_implication_chain_1_gaussian_theta_transformations : Prop := gaussian_integral_formula_gaussian_theta_transformations → theta_poisson_summation_gaussian_theta_transformations → theta_modular_transformation_gaussian_theta_transformations_2

def main_theorem_implication_chain_2_gaussian_theta_transformations : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_2 → theta_shift_by_integer_matrix → theta_modular_transform_under_integer_gaussian_theta_transformations_3 → theta_quasi_periodicity_and_lattice_sum →
    symplectic_group_generated_by_three_types → symplectic_action_well_definedness → theta_transforms_under_symplectic_action_gaussian_theta_transformations_3

def main_theorem_implication_chain_3_gaussian_theta_transformations : Prop :=
  theta_transforms_under_symplectic_action_gaussian_theta_transformations_3 → theta_series_analyticity_gaussian_theta_transformations_3 → theta_series_special_values_gaussian_theta_transformations_3 → symplectic_action_well_definedness →
    theta_nonvanishing_gaussian_theta_transformations_3 → theta_frame_transform_under_symplectic_gaussian_theta_transformations_3

def main_theorem_implication_chain_4_gaussian_theta_transformations : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_2 → theta_shift_by_integer_matrix → theta_quasi_periodicity_and_lattice_sum → theta_transform_under_symmetric_shift

def main_theorem_implication_chain_5 : Prop :=
  theta_transform_under_symmetric_shift → theta_series_analyticity_gaussian_theta_transformations_3 → theta_series_special_values_gaussian_theta_transformations_3 → theta_nonvanishing_gaussian_theta_transformations_3 →
    theta_frame_transform_under_symmetric_shift

def main_theorem_implication_chain_6 : Prop := theta_frame_transform_under_symmetric_shift → weighted_homogeneous_components_vanish

def conjunction_of_six_props_gaussian_theta_transformations : Prop :=
  theta_frame_transform_under_symplectic_gaussian_theta_transformations_3 → symplectic_action_well_definedness → symplectic_uniform_bound_property → polynomial_gaussian_summability_bound_gaussian_theta_transformations_3 →
    theta_series_special_values_gaussian_theta_transformations_3 → theta_frame_growth_bound

end bounded_height_framework_2.gaussian_theta_transformations

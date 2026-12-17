module
public import Proofs.theta_series_shift_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

variable {g : ℕ}

def theta_series_sum_gaussian_theta_transformations_3 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, let w : Fin g → ℂ := fun j => n j + (u j : ℂ) / a
    exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))

def int_to_complex_embedding_gaussian_theta_transformations_2 (m : Fin g → ℤ) : Fin g → ℂ := fun j => (m j : ℂ)

def modular_form_transformation_property (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ (m : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) = f z ∧
      f (z + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) =
        exp (-(Real.pi * I * a * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)) -
          2 * Real.pi * I * a * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ z)) * f z

def dual_submodule_dual_submodule_span (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  Submodule.span ℂ {F | ∃ f h, modular_form_transformation_property a τ f ∧ modular_form_transformation_property b τ h ∧ F = f * h}

def mixed_theta_factor (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) : ℂ :=
  let w : Fin g → ℂ := fun j => d j + (u j : ℂ) / a - (v j : ℂ) / b
  exp (Real.pi * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) * (w ⬝ᵥ τ *ᵥ w))

def upper_block_linear_action (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

def lower_block_linear_action (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

def fractional_linear_transformation (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  upper_block_linear_action γ τ * (lower_block_linear_action γ τ)⁻¹

def imaginary_part_lower_bound_condition (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ min (τ i i).im (τ j j).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m) ∧
      ∀ i j, |(τ i j).re| ≤ 1 / 2

def tau_deformation_by_basis (τ : Matrix (Fin g) (Fin g) ℂ) (t : upper_triangle_indices g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  τ + ∑ p, t p • symmetric_single_entry_matrix p

def eval_tau_at_c (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : derivation_rank_kernel_structure g M → ℂ :=
  fun c => theta_series_zero_linear_term M τ c

def tau_eigenvalue_span (g M : ℕ) : Set (derivation_rank_kernel_structure g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ, x = s • eval_tau_at_c M τ}

def vanishing_ideal_of_tau_set (g M : ℕ) : Ideal (MvPolynomial (derivation_rank_kernel_structure g M) ℂ) :=
  vanishingIdeal ℂ (tau_eigenvalue_span g M)

def divisibility_condition_gaussian_theta_transformations (M : ℕ) (c : derivation_rank_kernel_structure g M) : Prop :=
  ∀ j, M ∣ 4 * (c.1 j : ℕ) ∧ M ∣ 4 * (c.2 j : ℕ)

def mod2_reduction (M : ℕ) (c : derivation_rank_kernel_structure g M) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => 4 * (c.1 j : ℕ) / M % 2, fun j => 4 * (c.2 j : ℕ) / M % 2)

def good_finset_gaussian_theta_transformations (M : ℕ) (T : Finset (derivation_rank_kernel_structure g M)) : Prop :=
  (∀ c ∈ T, divisibility_condition_gaussian_theta_transformations M c) ∧
    Set.BijOn (mod2_reduction M) (T : Set (derivation_rank_kernel_structure g M)) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}

def product_of_variables_gaussian_theta_transformations {M : ℕ} (T : Finset (derivation_rank_kernel_structure g M)) : MvPolynomial (derivation_rank_kernel_structure g M) ℂ :=
  ∏ c ∈ T, X c

def eval_poly_at_point_gaussian_theta_transformations {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) (y : ℂ) : ℂ :=
  (F.map (MvPolynomial.eval s)).eval y

structure coordinate_change_data (ι : Type) (d : ℕ) where
  coord : Fin d → MvPolynomial ι ℂ
  sep : MvPolynomial ι ℂ
  eqn : Polynomial (MvPolynomial (Fin d) ℂ)
  field_sum_sq_bound : MvPolynomial (Fin d) ℂ
  index_zero_index_type_constructors_3 : ι → Polynomial (MvPolynomial (Fin d) ℂ)

namespace coordinate_change_data

variable {ι : Type} {d : ℕ} (𝒢 : coordinate_change_data ι d)

def coord_change_map (x : ι → ℂ) : Fin d → ℂ := fun j => eval x (𝒢.coord j)

def good_frame_structure_algebraic_number_theory_minkowski (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) : Prop :=
  𝒢.eqn.Monic ∧ Irreducible 𝒢.eqn ∧ 𝒢.field_sum_sq_bound ≠ 0 ∧
    (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P) ∧
    (∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations E (𝒢.coord_change_map x) (x i) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn (𝒢.coord_change_map x) (eval x 𝒢.sep) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 → eval x h ≠ 0 ∧
      ∀ i, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound * x i = eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) (𝒢.coord_change_map x) (eval x 𝒢.sep)) ∧
    (∀ (s : Fin d → ℂ) (y : ℂ), eval s 𝒢.field_sum_sq_bound ≠ 0 → eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.coord_change_map x = s ∧ eval x 𝒢.sep = y) ∧
    ∀ s : Fin d → ℂ, eval s 𝒢.field_sum_sq_bound ≠ 0 → (𝒢.eqn.map (MvPolynomial.eval s)).Separable

end coordinate_change_data

end bounded_height_framework_2.gaussian_theta_transformations

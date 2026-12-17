module
public import Proofs.galois_degree_discriminant_bound
public import Proofs.symplectic_theta_conjecture
public import Proofs.character_variety_prime_ideal
public import Proofs.posdef_matrix_cauchy_schwarz
public import Proofs.theta_series_nonvanishing_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

open Matrix Complex MvPolynomial

variable {g M : ℕ}

def bounded_integer_diophantine_approximation (C : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < C g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, congruent_transform Y U i i ≤ C g * Y.det

def mahler_measure_bound_height_discriminant_degree_bounds (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) ^ (g * (g - 1) / 2)

def mahler_measure_bound_conjecture : Prop :=
  bounded_integer_diophantine_approximation mahler_measure_bound_height_discriminant_degree_bounds

def lattice_reduction_property_height_discriminant_degree_bounds (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c g * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def scaled_bound_from_C (C : ℕ → ℝ) (g : ℕ) : ℝ :=
  1 / (C g * (g.factorial * g + 1))

def reduction_from_hypothesis : Prop :=
  ∀ C : ℕ → ℝ, bounded_integer_diophantine_approximation C → lattice_reduction_property_height_discriminant_degree_bounds (scaled_bound_from_C C)

def bounded_reduction_implication : Prop :=
  ∀ c : ℕ → ℝ, symplectic_action_well_definedness → lattice_reduction_property_height_discriminant_degree_bounds c → symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2 →
    positive_sequence_with_symplectic_property_height_discriminant_degree_bounds fun g => min (c g) (1 / 2)

def gaussian_lattice_sum_height_discriminant_degree_bounds (g : ℕ) (c : ℝ) : ℝ :=
  ∑' m : Fin g → ℤ, (∑ i, (m i : ℝ) ^ 2) *
    Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2))

def frame_bound_formula (g : ℕ) (c : ℝ) : ℕ :=
  ⌊4 * g / c ^ 2 + 4 * (Fintype.card (Option (upper_triangle_indices g)) + 1) *
    ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
      gaussian_lattice_sum_height_discriminant_degree_bounds g c) + 1⌋₊ + 1

def frame_nonvanishing_property_height_discriminant_degree_bounds (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0

def frame_bound_concrete : Prop :=
  frame_nonvanishing_property_height_discriminant_degree_bounds frame_bound_formula

def divisibility_frame_property (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0

def divisibility_from_frame_bound : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), symplectic_action_well_definedness → positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c →
    frame_nonvanishing_property_height_discriminant_degree_bounds M₁ → symplectic_invariance_nonvanishing →
      divisibility_frame_property fun g => 2 * max (M₁ g (c g)) 1

def theta_series_sum_height_discriminant_degree_bounds (g : ℕ) (c : ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))

def theta_bound_formula (g : ℕ) (c : ℝ) : ℕ :=
  ⌊2 * theta_series_sum_height_discriminant_degree_bounds g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2

def spectral_decay_property (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      (∃ c' : derivation_rank_kernel_structure g M, δ ≤ ‖theta_series_zero_linear_term M τ c'‖) ∧
      (∀ c' : derivation_rank_kernel_structure g M, ‖theta_series_zero_linear_term M τ c'‖ ≤ C) ∧
      ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
        ‖eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def spectral_decay_concrete : Prop :=
  spectral_decay_property theta_bound_formula

def closure_membership_property (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (tau_eigenvalue_span g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧ eval x (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
        x ∈ tau_eigenvalue_span g M

def affine_nullstellensatz_bound_exists : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), symplectic_action_well_definedness → positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c →
    theta_transform_conjecture → theta_local_analyticity → spectral_decay_property M₁ →
      closure_membership_property fun g => 2 * max (M₁ g (c g)) 1

def zero_locus_membership_via_finite_set (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (vanishing_ideal_of_tau_set g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧ eval x (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
        x ∈ tau_eigenvalue_span g M

def product_degree_bound_property : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, vanishing_ideal_is_prime_for_all_genus_and_level → nonzero_polynomial_in_ideal → divisibility_frame_property L₁ →
    theta_local_analyticity → closure_membership_property L₂ → generic_smoothness_property →
      zero_locus_density_property → covering_space_connected → local_parametrization_property_gaussian_theta_transformations →
        zero_locus_membership_via_finite_set fun g => L₁ g * L₂ g

def closure_membership_via_finite_set (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (character_variety_points g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
        eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) → x ∈ character_variety_points g M

def closure_degree_bound_exists : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), symplectic_action_well_definedness → positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c →
    theta_transformation_law_with_frames_gaussian_theta_transformations_2 → theta_local_analyticity → smooth_perturbation_property → spectral_decay_property M₁ →
      closure_membership_via_finite_set fun g => 2 * (M₁ g (c g) + 1)

def zero_locus_to_closure_membership (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_3 g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
        eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) → x ∈ character_variety_points g M

def product_closure_degree_bound : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, ideal_is_prime_gaussian_theta_transformations_5 → nontrivial_relation_property →
    divisibility_frame_property L₁ → theta_local_analyticity → smooth_perturbation_property →
      closure_membership_via_finite_set L₂ → generic_smoothness_property → zero_locus_density_property →
        covering_space_connected → local_parametrization_property_gaussian_theta_transformations → zero_locus_to_closure_membership fun g => L₁ g * L₂ g

def parametric_nullstellensatz_property (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∃ h : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ,
      (∃ τ, symmetric_positive_definite_complex_matrix τ ∧ eval (combined_theta_on_sum_type M τ) h ≠ 0) ∧
      ∀ x : derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ,
          (∀ τ, symmetric_positive_definite_complex_matrix τ → eval (combined_theta_on_sum_type M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * theta_series_zero_linear_term M τ c)
            (fun f => s ^ dimension_formula_g g * extended_frame_determinant M τ f)

def scaled_degree_bound_implies_parametric : Prop :=
  ∀ L : ℕ → ℕ, zero_locus_to_closure_membership L → nonvanishing_on_divisible_level →
    parametric_nullstellensatz_property fun g => 4 * L g

def theta_series_bound_property (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    imaginary_part_lower_bound_condition c τ → ∀ κ : ℝ, K g c ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def explicit_bound_function_height_discriminant_degree_bounds (g : ℕ) (c : ℝ) : ℝ :=
  (2 * g + 1) / c ^ 2

def explicit_bound_satisfies_theta_property : Prop :=
  theta_series_bound_property explicit_bound_function_height_discriminant_degree_bounds

def fourier_coefficient_bound_property (N₀ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ a b : ℕ, N₀ g c ≤ a → N₀ g c ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      ∀ F : (Fin g → ℂ) → ℂ, modular_form_transformation_property (a + b) τ F → F ∈ dual_submodule_dual_submodule_span a b τ

def ceiling_of_K_gives_fourier_bound_height_discriminant_degree_bounds : Prop :=
  ∀ K : ℕ → ℝ → ℝ, theta_spanning_property_gaussian_theta_transformations_2 → theta_span_submodule → theta_product_formula_gaussian_theta_transformations →
    theta_series_bound_property K → fourier_coefficient_bound_property fun g c => ⌈2 * K g c⌉₊ + 1

def integer_fourier_bound_property (N₀ : ℕ → ℕ) : Prop :=
  ∀ g a b : ℕ, N₀ g ≤ a → N₀ g ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ F : (Fin g → ℂ) → ℂ, modular_form_transformation_property (a + b) τ F → F ∈ dual_submodule_dual_submodule_span a b τ

def max_of_N0_satisfies_integer_fourier_bound : Prop :=
  ∀ (c : ℕ → ℝ) (N₀ : ℕ → ℝ → ℕ), symplectic_action_well_definedness → positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c →
    fourier_coefficient_bound_property N₀ → symplectic_transformation_theta →
      integer_fourier_bound_property fun g => max (N₀ g (c g)) 1

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

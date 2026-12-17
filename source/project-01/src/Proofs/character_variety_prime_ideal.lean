module
public import Proofs.symplectic_theta_conjecture
public import Proofs.fourier_vanishing_ideal
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

def character_variety_points (g M : ℕ) : Set (derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ,
    x = Sum.elim (fun c => s * theta_series_zero_linear_term M τ c) (fun f => s ^ dimension_formula_g g * extended_frame_determinant M τ f)}

def vanishing_ideal_gaussian_theta_transformations_3 (g M : ℕ) : Ideal (MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ) :=
  vanishingIdeal ℂ (character_variety_points g M)

def smooth_perturbation_property : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : upper_triangle_indices g → ℂ, ‖t‖ < ε → symmetric_positive_definite_complex_matrix (tau_deformation_by_basis τ t)) ∧
    ∀ f : Frame g M,
      ContDiffOn ℂ 1 (fun t => extended_frame_determinant M (tau_deformation_by_basis τ t) f) (Metric.ball 0 ε)

def ideal_is_prime_gaussian_theta_transformations_5 : Prop :=
  ∀ g M : ℕ, (vanishing_ideal_gaussian_theta_transformations_3 g M).IsPrime

def prime_from_smoothness_gaussian_theta_transformations_3 : Prop :=
  theta_local_analyticity → smooth_perturbation_property → ideal_is_prime_gaussian_theta_transformations_5

def nontrivial_relation_property : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishing_ideal_gaussian_theta_transformations_3 g M

def relation_from_conjecture : Prop :=
  weighted_homogeneous_independence_bound_gaussian_theta_transformations_3 → nontrivial_relation_property

def closure_membership_from_divisibility : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (character_variety_points g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
        eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) → x ∈ character_variety_points g M

def hypothesis_chain_a_gaussian_theta_transformations : Prop :=
  symplectic_action_well_definedness → symplectic_uniform_bound_property → theta_transformation_law_with_frames_gaussian_theta_transformations_2 → theta_local_analyticity →
    smooth_perturbation_property → uniform_exponential_decay_bound → closure_membership_from_divisibility

def zero_locus_membership_condition_gaussian_theta_transformations : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_3 g M),
      (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
        eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) → x ∈ character_variety_points g M

def hypothesis_chain_b_gaussian_theta_transformations : Prop :=
  ideal_is_prime_gaussian_theta_transformations_5 → nontrivial_relation_property → frame_nonvanishing_property_gaussian_theta_transformations_2 →
    theta_local_analyticity → smooth_perturbation_property → closure_membership_from_divisibility → generic_smoothness_property →
      zero_locus_density_property → covering_space_connected → local_parametrization_property_gaussian_theta_transformations → zero_locus_membership_condition_gaussian_theta_transformations

def hypothesis_chain_c_gaussian_theta_transformations : Prop :=
  zero_locus_membership_condition_gaussian_theta_transformations → nonvanishing_on_divisible_level → frame_nonvanishing_property_gaussian_theta_transformations_3

end bounded_height_framework_2.gaussian_theta_transformations

module
public import Proofs.fourier_vanishing_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

def psd_quadratic_form {g : ℕ} (T : upper_triangle_indices g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : upper_triangle_indices g, (T p : ℝ) * x p.1.1 * x p.1.2

def diagonal_sum_gaussian_theta_transformations_2 {g : ℕ} (T : upper_triangle_indices g → ℤ) : ℤ :=
  ∑ j : Fin g, T ⟨(j, j), le_refl j⟩

def theta_transformation_law_gaussian_theta_transformations_4 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T → good_finset_gaussian_theta_transformations M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∃ h : ℂ, h ^ 2 = (lower_block_linear_action γ τ).det ∧
          ∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c)

def theta_transformation_law_with_frames_gaussian_theta_transformations_2 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T → good_finset_gaussian_theta_transformations M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
        ∃ h : ℂ, h ^ 2 = (lower_block_linear_action γ τ).det ∧
          (∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c)) ∧
          ∀ f : Frame g M, extended_frame_determinant M (fractional_linear_transformation γ τ) f =
            h ^ dimension_formula_g g * (∏ s, ζ (f s)) * extended_frame_determinant M τ (fun s => σ (f s))

def main_implication_a_gaussian_theta_transformations : Prop :=
  theta_transformation_law_gaussian_theta_transformations_4 → theta_series_analyticity_gaussian_theta_transformations_3 → theta_series_special_values_gaussian_theta_transformations_3 → symplectic_action_well_definedness →
    theta_nonvanishing_gaussian_theta_transformations_3 → theta_transformation_law_with_frames_gaussian_theta_transformations_2

def imaginary_part_determinant_identity : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ((fractional_linear_transformation γ τ).map Complex.im).det =
        (τ.map Complex.im).det / ‖(lower_block_linear_action γ τ).det‖ ^ 2

def psd_matrix_counting_bound : Prop :=
  ∀ g : ℕ, ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → ∃ s : Finset (upper_triangle_indices g → ℤ),
    (∀ T, psd_quadratic_form T → (diagonal_sum_gaussian_theta_transformations_2 T : ℝ) ≤ X → T ∈ s) ∧
      (s.card : ℝ) ≤ (C * X + 1) ^ (g * (g + 1) / 2)

def vanishing_via_approximation : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (upper_triangle_indices g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → psd_quadratic_form T ∧ ρ * k ≤ diagonal_sum_gaussian_theta_transformations_2 T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
          HasSum (fun T : upper_triangle_indices g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (eval (fun c => ζ c * theta_series_zero_linear_term M τ (σ c)) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → eval (theta_series_zero_linear_term M τ) G = 0

def vanishing_via_approximation_with_frames : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (multiplicity_on_sum_type g M) k →
    (∀ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (upper_triangle_indices g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → psd_quadratic_form T ∧ ρ * k ≤ diagonal_sum_gaussian_theta_transformations_2 T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
          HasSum (fun T : upper_triangle_indices g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (aeval (Sum.elim (fun c => ζ c * theta_series_zero_linear_term M τ (σ c))
              (fun f => (∏ s, ζ (f s)) * extended_frame_determinant M τ (fun s => σ (f s)))) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → aeval (combined_theta_on_sum_type M τ) G = 0

def linear_independence_bound_gaussian_theta_transformations : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (derivation_rank_kernel_structure g M) ℂ),
    (∀ G ∈ s, G.IsHomogeneous k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} =>
      eval (theta_series_zero_linear_term M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def main_implication_b_gaussian_theta_transformations : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_2 → theta_shift_by_integer_matrix → theta_modular_transform_under_integer_gaussian_theta_transformations_3 → theta_quasi_periodicity_and_lattice_sum →
    symplectic_group_generated_by_three_types → symplectic_action_well_definedness → theta_transformation_law_gaussian_theta_transformations_4

def main_implication_c_gaussian_theta_transformations : Prop :=
  theta_transformation_law_with_frames_gaussian_theta_transformations_2 → symplectic_action_well_definedness → imaginary_part_determinant_identity → positive_definite_integer_reduction_bound_gaussian_theta_transformations_2 →
    symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_2 → symplectic_uniform_bound_property → polynomial_gaussian_summability_bound_gaussian_theta_transformations_3 → local_uniform_bound_gaussian_theta_transformations → theta_series_special_values_gaussian_theta_transformations_3 →
      vanishing_via_approximation_with_frames

def frame_to_matrix_reduction : Prop := vanishing_via_approximation_with_frames → vanishing_via_approximation

def conjecture_A_fourier_approximation_chain : Prop :=
  fourier_approximation_existence_gaussian_theta_transformations_3 → psd_matrix_counting_bound → vanishing_via_approximation_with_frames → weighted_homogeneous_independence_bound_gaussian_theta_transformations_3

def conjecture_B_fourier_approximation_chain : Prop :=
  fourier_approximation_existence_gaussian_theta_transformations_3 → psd_matrix_counting_bound → vanishing_via_approximation → linear_independence_bound_gaussian_theta_transformations

def implication_step_vanishing_to_nonzero_ideal_polynomial : Prop := linear_independence_bound_gaussian_theta_transformations → nonzero_polynomial_in_ideal

theorem theorem_chain_step (hF : fourier_approximation_existence_gaussian_theta_transformations_3) (hC : psd_matrix_counting_bound)
    (hV : vanishing_via_approximation_with_frames) (hN : frame_to_matrix_reduction) (hB : conjecture_B_fourier_approximation_chain)
    (h : implication_step_vanishing_to_nonzero_ideal_polynomial) : nonzero_polynomial_in_ideal :=
  h (hB hF hC (hN hV))

theorem theorem_apply_conjecture_A (hF : fourier_approximation_existence_gaussian_theta_transformations_3) (hC : psd_matrix_counting_bound)
    (hV : vanishing_via_approximation_with_frames) (h : conjecture_A_fourier_approximation_chain) : weighted_homogeneous_independence_bound_gaussian_theta_transformations_3 :=
  h hF hC hV

def theta_transformed {g M : ℕ} (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ζ : derivation_rank_kernel_structure g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => ζ c * theta_series_zero_linear_term M τ (σ c))
    (fun f => (∏ s, ζ (f s)) * extended_frame_determinant M τ (fun s => σ (f s)))

def fourier_expansion_property (g L : ℕ) (t : ℝ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∃ a : (upper_triangle_indices g → ℤ) → ℂ, (∀ T, a T ≠ 0 → psd_quadratic_form T ∧ t ≤ diagonal_sum_gaussian_theta_transformations_2 T) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      HasSum (fun T : upper_triangle_indices g → ℤ => a T *
          exp (2 * Real.pi * I * (∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2) / L)) (F τ)

def weighted_norm_gaussian_theta_transformations {g : ℕ} (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ‖F τ‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)

def symplectic_invariance_conjecture : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      ∃ (σ' : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ' : derivation_rank_kernel_structure g M → ℂ),
        (∀ c, ζ' c ^ (8 * M ^ 2) = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
          ∃ h : ℂ, h ^ 2 = (lower_block_linear_action γ τ).det ∧
            ∀ (k : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ),
              G.IsWeightedHomogeneous (multiplicity_on_sum_type g M) k →
              aeval (theta_transformed σ ζ (fractional_linear_transformation γ τ)) G =
                h ^ k * aeval (theta_transformed σ' ζ' τ) G

def continuity_conjecture : Prop :=
  ∀ (g M : ℕ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ),
    ContinuousOn (fun τ => aeval (theta_transformed σ ζ τ) G) {τ | symmetric_positive_definite_complex_matrix τ}

def maximum_principle_conjecture : Prop :=
  ∀ (g : ℕ) (c a : ℝ) (ι : Type) [Finite ι] [Nonempty ι]
    (F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ), 0 < c → 0 ≤ a →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, imaginary_part_lower_bound_condition c (fractional_linear_transformation γ τ)) →
    (∀ i, ContinuousOn (F i) {τ | symmetric_positive_definite_complex_matrix τ}) →
    (∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ i, ∃ j, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ‖F i (fractional_linear_transformation γ τ)‖ * ((fractional_linear_transformation γ τ).map Complex.im).det ^ a =
        ‖F j τ‖ * (τ.map Complex.im).det ^ a) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
      imaginary_part_lower_bound_condition c τ → R ≤ ∑ j, (τ j j).im → ‖F i τ‖ * (τ.map Complex.im).det ^ a ≤ ε) →
    ∃ i, ∃ τ₀ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ₀ ∧ imaginary_part_lower_bound_condition c τ₀ ∧
      ∀ j (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
        ‖F j τ‖ * (τ.map Complex.im).det ^ a ≤ ‖F i τ₀‖ * (τ₀.map Complex.im).det ^ a

def vanishing_conjecture : Prop :=
  ∀ (g L : ℕ) (c : ℝ), 0 < L → 0 < c → ∃ ρ₀ : ℝ, ∀ (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ₀ : Matrix (Fin g) (Fin g) ℂ), 1 ≤ k → fourier_expansion_property g L (ρ₀ * k) F → symmetric_positive_definite_complex_matrix τ₀ →
    imaginary_part_lower_bound_condition c τ₀ →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → weighted_norm_gaussian_theta_transformations k F τ ≤ weighted_norm_gaussian_theta_transformations k F τ₀) →
    F τ₀ = 0

def homogeneous_vanishing_property (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      fourier_expansion_property g L (ρ * k) (fun τ => eval (fun c => ζ c * theta_series_zero_linear_term M τ (σ c)) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → eval (theta_series_zero_linear_term M τ) G = 0

def inductive_decay_conjecture : Prop :=
  ∀ g M L : ℕ, 2 ∣ M → 0 < M → 0 < L → ∀ ρ' : ℝ, homogeneous_vanishing_property g M L ρ' →
    ∃ ρ : ℝ, ∀ c : ℝ, 0 < c → ∀ (k : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure (g + 1) M ⊕
      Frame (g + 1) M) ℂ), 1 ≤ k → G.IsWeightedHomogeneous (multiplicity_on_sum_type (g + 1) M) k →
      (∀ (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M)
        (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        fourier_expansion_property (g + 1) L (ρ * k) (fun τ => aeval (theta_transformed σ ζ τ) G)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M)
        (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
          R ≤ ∑ j, (τ j j).im → weighted_norm_gaussian_theta_transformations k (fun τ => aeval (theta_transformed σ ζ τ) G) τ ≤ ε

def main_conjecture_full_implication_chain : Prop :=
  symplectic_invariance_conjecture → continuity_conjecture → symplectic_action_well_definedness → imaginary_part_determinant_identity → symplectic_uniform_bound_property →
    maximum_principle_conjecture → vanishing_conjecture → inductive_decay_conjecture → vanishing_via_approximation_with_frames

def alternative_path_implies_symplectic_invariance_gaussian_theta_transformations_3 : Prop := theta_transformation_law_with_frames_gaussian_theta_transformations_2 → symplectic_invariance_conjecture

def frame_analyticity_and_continuity_implies_continuity_conjecture : Prop := frame_function_analyticity → polynomial_combination_analyticity → continuity_conjecture

def local_bound_special_values_summability_implies_inductive_decay : Prop :=
  local_uniform_bound_gaussian_theta_transformations → theta_series_special_values_gaussian_theta_transformations_3 → polynomial_gaussian_summability_bound_gaussian_theta_transformations_3 → inductive_decay_conjecture

theorem main_theorem_from_all_hypotheses_gaussian_theta_transformations (left_kernel_of_one_minus_eps : theta_transformation_law_with_frames_gaussian_theta_transformations_2) (hG : frame_function_analyticity)
    (hP : polynomial_combination_analyticity) (hA : symplectic_action_well_definedness) (hI : imaginary_part_determinant_identity)
    (hR : symplectic_uniform_bound_property)
    (hM : maximum_principle_conjecture) (hL : vanishing_conjecture) (hS : local_uniform_bound_gaussian_theta_transformations)
    (hD : theta_series_special_values_gaussian_theta_transformations_3) (gaussian_summability_bound : polynomial_gaussian_summability_bound_gaussian_theta_transformations_3) (alt_path_symplectic : alternative_path_implies_symplectic_invariance_gaussian_theta_transformations_3)
    (h_analyticity_3 : frame_analyticity_and_continuity_implies_continuity_conjecture) (hC : local_bound_special_values_summability_implies_inductive_decay) (h : main_conjecture_full_implication_chain) :
    vanishing_via_approximation_with_frames :=
  h (alt_path_symplectic left_kernel_of_one_minus_eps) (h_analyticity_3 hG hP) hA hI hR hM hL (hC hS hD gaussian_summability_bound)

end bounded_height_framework_2.gaussian_theta_transformations

import Proofs.valid_partition_conjecture
import Proofs.number_theoretic_transfer

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.N
open Matrix Complex

def reduced_triangular_form_membership {g : ℕ} (τ : triplet_structure g) : Prop := τ ∈ symm_implies g ∧ (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

def truncated_composition_in_kernel (g : ℕ) : ℕ := 2 * ((g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1))

def reduction_main_conjunction : Prop := ∀ g, (∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, reduced_triangular_form_membership (multiplicative_action_instance γ.1 τ)) ∧ ∀ τ : triplet_structure g, reduced_triangular_form_membership τ → hermite_reduction_conditions (1 / truncated_composition_in_kernel g) τ

def auxiliary_bound_n (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2
def auxiliary_bound_gn (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2
def composite_bound_g_siegel_theta_bound (g : ℕ) : ℕ := 2 * auxiliary_bound_gn g (truncated_composition_in_kernel g) * (2 * auxiliary_bound_n g (truncated_composition_in_kernel g))
def auxiliary_bound_g_squared (g : ℕ) : ℕ := 2 * (4 * g + 3) * truncated_composition_in_kernel g ^ 2 + 1
def height_lower_approx (g : ℕ) : ℕ := ((2 * auxiliary_bound_g_squared g) ^ (2 * g) + 1) * ((g + 1) * ((g + 1) * (2 * auxiliary_bound_g_squared g) ^ 2) ^ g) + 16
def factorial_bound_siegel_theta_bound (g : ℕ) : ℕ := 2 * auxiliary_bound_g_squared g * (height_lower_approx g).factorial
def product_bound_gn (g n : ℕ) : ℕ := composite_bound_g_siegel_theta_bound g * factorial_bound_siegel_theta_bound g * auxiliary_bound_n g n
def c_vertex_element (g n : ℕ) : ℕ := (6 * n ^ 2) ^ (g * 4 ^ g) + 32 * n

def bounded_product_condition (g M n : ℕ) : Prop := ∀ τ : triplet_structure g, hermite_reduction_conditions (1 / n) τ → (∃ i, 1 / (c_vertex_element g n : ℝ) ≤ ‖rational_theta_series M τ i‖) ∧
  (∀ i, ‖rational_theta_series M τ i‖ ≤ c_vertex_element g n) ∧
  ∀ T ∈ all_valid_partitions_finset g M, ‖∏ i ∈ T, rational_theta_series M τ i‖ ≤ c_vertex_element g n * Real.exp (-(1 / (c_vertex_element g n : ℝ) * ∑ i, (τ i i).im))

def divisibility_and_base_condition : Prop := ∀ g n M, 0 < n → 0 < M → product_bound_gn g n ∣ M → 4 ∣ M ∧ Base g M (1 / n) (all_valid_partitions_finset g M) ∧ bounded_product_condition g M n

def ring_iso_image_condition : Prop := ∀ g L, 0 < L → composite_bound_g_siegel_theta_bound g ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ symm_implies g, ∃ τ' ∈ symm_implies g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : fin_g_coproduct g → ℤ, σ (coefficient_true_branch τ fun i => (y i : ℚ) / L) =
      κ * coefficient_true_branch τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : matrix_over g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

def log_height_bound_siegel_theta_bound (tag_of : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop := ∀ g, 0 < tag_of g ∧ ∀ M, 0 < M → tag_of g ∣ M →
  ∀ (τ : triplet_structure g) (k : gaussian_sum_period_domain.vector_field_and_frame_conditions) [NumberField k] (c₀ : separating_model_data g M) (y : separating_model_data g M → k),
    gaussian_sum_period_domain.monotone_predicate_le M k τ → rational_theta_series M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = growth_factor_growth_sequence_moments M c₀ τ c) →
    Height.logHeight y ≤ A g M * (Module.finrank ℚ k : ℝ) ^ B g * (1 + Real.log |(NumberField.discr k : ℝ)|)

def multivariate_polynomial_vanishing_siegel_theta_bound (tag_of : ℕ → ℕ) (rel : ℕ → ℕ → ℕ) : Prop := ∀ g, 0 < tag_of g ∧ ∀ M, 0 < M → tag_of g ∣ M →
  (∀ f : Option (Option (good_uniformization_hypotheses.finset_inr_univ g)) → separating_model_data g M, ∃ R : MvPolynomial (Option (Option (good_uniformization_hypotheses.finset_inr_univ g))) ℤ, R ≠ 0 ∧
    linear_recurrence_and_polynomial_bounds.integer_matrix_properties R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ symm_implies g, MvPolynomial.aeval (fun o => s * rational_theta_series M τ (f o)) R = 0) ∧
  ∀ (E : Fin g → separating_model_data g M) (f : Option (good_uniformization_hypotheses.finset_inr_univ g) → separating_model_data g M), ∃ R : MvPolynomial (Option (Option (good_uniformization_hypotheses.finset_inr_univ g))) ℤ, R ≠ 0 ∧
    linear_recurrence_and_polynomial_bounds.integer_matrix_properties R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ symm_implies g, MvPolynomial.aeval (fun o : Option (Option (good_uniformization_hypotheses.finset_inr_univ g)) =>
      o.elim (s ^ (g + 2) * (Matrix.of fun i j => good_uniformization_hypotheses.tau_shifted_sum τ (fun a => ((E i a : ℕ) : ℂ) / M) j).det)
        fun i => s * rational_theta_series M τ (f i)) R = 0

theorem positivity_siegel_theta_bound_2 (g : ℕ) : 0 < truncated_composition_in_kernel g := by unfold truncated_composition_in_kernel; positivity

theorem positivity_siegel_theta_bound_3 (g : ℕ) : 0 < composite_bound_g_siegel_theta_bound g := by unfold composite_bound_g_siegel_theta_bound auxiliary_bound_gn auxiliary_bound_n; positivity

theorem positivity_siegel_theta_bound_4 (g n : ℕ) : 0 < product_bound_gn g n := by
  have := positivity_siegel_theta_bound_3 g
  unfold product_bound_gn factorial_bound_siegel_theta_bound auxiliary_bound_g_squared auxiliary_bound_n; positivity

end matrix_quadratic_form_bounds.N

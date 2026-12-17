module
public import Proofs.gaussian_sum_bounds
public import Proofs.gaussian_theta_decomposition
public import Proofs.smooth_function_subalgebra
import Proofs.gauss_sum_norm_inequality
public import Proofs.gaussian_theta_bounds_5
import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

theorem matrix_vector_lower_bound {g M : ℕ} {c : ℝ} (hM : 0 < M) (hA : combined_approximation_property_gaussian_theta_transformations g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → ∃ a : derivation_rank_kernel_structure g M, 1 / 2 ≤ ‖theta_series_zero_linear_term M τ a‖ := by
  intro τ hτ
  have : NeZero M := ⟨hM.ne'⟩
  have hδ : (1 : ℝ) / factorial_bound_gaussian_theta_transformations g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast factorial_bound_at_least_two g)
  have hC : approximation_error_bound_gaussian_theta_transformations_4 g c (1 / 2) M := ((hA g le_rfl).1).mono hδ
  have hu : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℝ) / M) = 0 := by
    funext j
    simp
  have h1 := hC τ hτ 0 (by simp) 0 (by simp)
  have h_siegel_exists : theta_function_kernel τ 0 (0 : Fin g → ℝ) = 1 := by simp [theta_function_kernel]
  have hw0 : multiset_product_of_reals 0 (0 : Fin g → ℝ) = 1 := by simp [multiset_product_of_reals]
  rw [hu, h_siegel_exists, hw0, mul_one, norm_one, mul_one] at h1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hle : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := div_le_self (by norm_num) hM1
  have homogeneous_component_mul_of_homogeneous : 1 / 2 ≤ ‖scaled_lattice_sum 0 M τ 0 0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (scaled_lattice_sum 0 M τ 0 0)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  obtain ⟨l, hl, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := existence_bounded_coefficient_decomposition_gaussian_theta_transformations hM (0 : Fin g → ℤ)
  have hsum := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 0 τ hτ.1 0
  rw [hu] at hsum
  have h_pos_zero_two : ∀ c, rational_point_lattice_term 0 M τ 0 c = theta_series_zero_linear_term M τ c := fun c => by
    rw [theta_series_zero_linear_term]
    exact (eq_zero_gaussian_theta_transformations M τ 0 c).symm
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => ‖theta_series_zero_linear_term M τ c‖) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  calc 1 / 2 ≤ ‖scaled_lattice_sum 0 M τ 0 0‖ := homogeneous_component_mul_of_homogeneous
    _ = ‖∑ c, l c * theta_series_zero_linear_term M τ c‖ := by simp only [hsum, h_pos_zero_two]
    _ ≤ ∑ c, ‖l c‖ * ‖theta_series_zero_linear_term M τ c‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ c, ‖l c‖ * ‖theta_series_zero_linear_term M τ c₀‖ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ c, ‖l c‖) * ‖theta_series_zero_linear_term M τ c₀‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖theta_series_zero_linear_term M τ c₀‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖theta_series_zero_linear_term M τ c₀‖ := one_mul _

theorem matrix_vector_uniform_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (M₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
      ∃ a : derivation_rank_kernel_structure g M, c₀ ≤ ‖theta_series_zero_linear_term M τ a‖ := by
  obtain ⟨M₀, h_continuous_bound⟩ := prop_eventually_holds g hc
  exact ⟨M₀, 1 / 2, by norm_num, fun M hM omega1_relation =>
    matrix_vector_lower_bound omega1_relation (h_continuous_bound M hM)⟩

end bounded_height_framework_2.gaussian_theta_transformations

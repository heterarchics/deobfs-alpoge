import Proofs.diophantine_height_bounds

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open MvPolynomial
open bounded_height_framework_2.E.diophantine_approximation_main_2 (nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times four_times_k node_scale_map weight_vector_witt_vector_weight_filtration max_poly_weight)

namespace count_bound_decay_rate

theorem formula_count_bound_decay_rate (n k : ℕ) : (count_bound_formula n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [count_bound_formula]

theorem tau_coefficient_quadratic_bound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold sum_lo_sq_times
  rw [Nat.ceil_le, formula_count_bound_decay_rate]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem range_count_bound_decay_rate (k : ℕ) (hk : 1 ≤ k) : 0 < decay_rate_formula k ∧ decay_rate_formula k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold decay_rate_formula
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem inverse_range_x (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (count_bound_formula n k : ℝ) ∧ 1 / (count_bound_formula n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have z_sub_x_ne_zero : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [formula_count_bound_decay_rate]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) z_sub_x_ne_zero⟩

theorem lower_bound_count_bound_decay_rate (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ four_times_k k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [four_times_k, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem ratio_a_over_k_bounds (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / four_times_k k ∧ a / four_times_k k ≤ 1 / 4 := by
  have h4 := lower_bound_count_bound_decay_rate k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem node_scale_map_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ node_scale_map n k ∧ node_scale_map n k ≤ 1 / 4 := by
  have := range_count_bound_decay_rate k hk
  have := inverse_range_x n k hk
  exact ratio_a_over_k_bounds k hk (by linarith) (by linarith)

theorem scaled_opaque_fn_n_k_bound (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have residue_ring_hom : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold node_scale_map decay_rate_formula four_times_k
    rw [formula_count_bound_decay_rate]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := ratio_a_over_k_bounds k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity) (by linarith)
  simpa [four_times_k] using this.2

theorem product_opaque_fn_tau_bound {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ∧ (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ≤ 1 / 4 := by
  have ht := node_scale_map_bounds n k hk
  have hκ : (sum_lo_sq_times n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast tau_coefficient_quadratic_bound n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := scaled_opaque_fn_n_k_bound n k hk hnk

theorem weight_of_mv_polynomial_variable {ι : Type} (w : ι → ℕ) (i : ι) : max_poly_weight w (X i : MvPolynomial ι ℤ) = w i := by
  simp [max_poly_weight, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end count_bound_decay_rate

open count_bound_decay_rate in
theorem auxiliary_weight_bounds_holds : auxiliary_weight_bounds := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := node_scale_map_bounds n k hk
  have he := range_count_bound_decay_rate k hk
  have hr := inverse_range_x n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, tau_coefficient_quadratic_bound n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact product_opaque_fn_tau_bound n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [evaluation_with_poly_map, weight_vector_witt_vector_weight_filtration, mv_poly_variable_map, weight_of_mv_polynomial_variable] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [lower_bound_count_bound_decay_rate k hk])
      · simpa [one_div] using product_opaque_fn_tau_bound n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using ratio_a_over_k_bounds k hk (a := 1 / 4 + decay_rate_formula k) (by linarith) (by linarith)
      · simpa [one_div] using ratio_a_over_k_bounds k hk (a := 1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) (by linarith) (by linarith)
  · simp [evaluation_with_poly_map, weight_vector_witt_vector_weight_filtration, nonzero_label, mv_poly_variable_map, weight_of_mv_polynomial_variable]

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2

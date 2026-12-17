import Proofs.witt_vector_binomial_series

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

private theorem ceiling_bound_under_quadratic_constraint {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(scaling_factor_bounds_group n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (scaling_factor_bounds_group n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold scaling_factor_bounds_group; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

private theorem degree_bound_function_sandwich (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (h_diag_bound : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (degree_bound_function_bounds_group n k γ i : ℝ) ≤ scaling_factor_bounds_group n k * γ i + (n + 1) * k ∧
      degree_bound_function_bounds_group n k γ i ≤ 3 * k ^ 5 := by
  have hc := ceiling_bound_under_quadratic_constraint (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold degree_bound_function_bounds_group
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (scaling_factor_bounds_group n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold degree_bound_function_bounds_group
    omega

theorem main_construction_bounds_2 (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {diophantine_condition : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (left_kernel_of_one_minus_eps : 0 < J) (hC : bounded_height_framework.hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (ceiling_weighted_value n k τ l : ℝ) ≤ scaling_factor_bounds_group n k * τ l + 1 ∧
      ceiling_weighted_value n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (scaling_factor_bounds_group n k : ℝ) * γ i + n
      * k ≤ degree_bound_function_bounds_group n k γ i ∧
      n * k + degree_bound_function_bounds_group n k γ i ≤ teichmuller_scaling_factor n k ∧
      normalized_bound n k * degree_bound_function_bounds_group n k γ i ≤ normalized_gamma_shift k γ i) ∧
    4 * teichmuller_scaling_factor n k + 2 * k ≤ large_threshold_bounds_group k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (scaling_factor_bounds_group n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold scaling_factor_bounds_group; push_cast; ring
  have hE : teichmuller_scaling_factor n k = 12 * ((n + 1) * k ^ 5) := by unfold teichmuller_scaling_factor scaling_factor_bounds_group; ring
  have hgk_component : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h_eval_vanishes, hτ⟩ := hC.1 l
    have ring_equiv_mul_div_identity : 0 ≤ bounded_height_framework.negation_vector (z l) := Real.log_nonneg (le_max_left _ _)
    have g_nonzero_tau : 0 ≤ τ l := by nlinarith
    refine ⟨g_nonzero_tau, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (scaling_factor_bounds_group n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, h_diag_bound, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (bounded_height_framework.negation_vector (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have ring_equiv_mul_div_identity : 0 ≤ bounded_height_framework.negation_vector (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ left_kernel_of_one_minus_eps]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h_assumption : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, local_cont_diff_congruence_2⟩ := degree_bound_function_sandwich hk hnk h_diag_bound h_assumption
    refine ⟨h_diag_bound, h_assumption, ?_, ?_, ?_⟩
    · unfold degree_bound_function_bounds_group
      push_cast
      linarith [Nat.le_ceil ((scaling_factor_bounds_group n k : ℝ) * γ i)]
    · have hc := ceiling_bound_under_quadratic_constraint (n := n) h_assumption
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold degree_bound_function_bounds_group
      omega
    · have valuation_descend : (degree_bound_function_bounds_group n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast local_cont_diff_congruence_2
      have hA : 1 / (scaling_factor_bounds_group n k : ℝ) * degree_bound_function_bounds_group n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (degree_bound_function_bounds_group n k γ i : ℝ) ≤ scaling_factor_bounds_group n k * γ i + (n         + 1) * k := hD1
          _ = (γ i + 1 / (4 * k)) * scaling_factor_bounds_group n k := by rw [hr]; field_simp
      have hB : small_error_bound_bounds_group k * degree_bound_function_bounds_group n k γ i ≤ 1 / (4 * k) :=        by
        calc small_error_bound_bounds_group k * degree_bound_function_bounds_group n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold small_error_bound_bounds_group; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold normalized_bound normalized_gamma_shift
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold linear_factor_bounds_group; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold large_threshold_bounds_group
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations

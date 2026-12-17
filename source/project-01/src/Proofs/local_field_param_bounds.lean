import Proofs.bounded_rule_computability

namespace bounded_height_framework_2.E.local_field_graph_evaluation
open entropy_decomposition_determinant

theorem error_term_decay_inequality_local_field_graph_evaluation_2 : error_term_decay_inequality_local_field_graph_evaluation_3 := by
  intro k F m C γ l₀ hk hm h_eval_factor valuation_compat_3 hC h_diag_bound_2 hγ
  subst hm
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h_eta_2 : (0:ℝ) < k := by linarith
  have hK0 : (k:ℝ) ≠ 0 := ne_of_gt h_eta_2
  have h_norm_pos_4 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at h_eval_factor
    · exact h0
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_norm_pos_4
  have hl : 0 < l₀ := by
    by_contra hl; push_neg at hl
    nlinarith
  push_cast
  have habs : |C - γ| ≤ 3 * (k:ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 9 * (k:ℝ) ^ 2 := by nlinarith
  have h_one_le_pow : (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 4 := by nlinarith [pow_nonneg h_eta_2.le 3]
  have h1 : (|C - γ| + 2 * C) * (1 / (20 * (k:ℝ) ^ 4)) ≤ 1 / (2 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hX (show (0:ℝ) ≤ 2 * k by linarith)]
  have h2 : 1 / (2 * (k:ℝ) * F) / l₀ ≤ 1 / (2 * k) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith
  have h3 : 1 / (2 * (k:ℝ)) + 1 / (2 * k) = 1 / k := by
    rw [← add_div]; rw [div_eq_div_iff (by linarith) hK0]; ring
  linarith

theorem parameter_inequality_chain_local_field_graph_evaluation_2 : parameter_inequality_chain_local_field_graph_evaluation_3 := by
  intro k F m A scaled_partial_sum_probabilistic_independence_bounds_2 hk hm hA hs hFs
  have h_norm_pos_4 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_norm_pos_4
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) k, Nat.one_le_pow 4 k hk]
  · nlinarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F * scaled_partial_sum_probabilistic_independence_bounds_2 by linarith)]

theorem sigma_cubed_parameter_bounds_consequence : sigma_cubed_parameter_bounds := by
  intro k F m p scaled_partial_sum_probabilistic_independence_bounds_2 σ hk hm hFs hs hσ hp
  have h_norm_pos_4 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  push_cast at hσ
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_norm_pos_4
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsN : 0 < scaled_partial_sum_probabilistic_independence_bounds_2 := by
    by_contra h; push_neg at h; nlinarith
  have exp_upper_bound : (2:ℝ) * k ≤ 2 * k * F := by nlinarith
  have hσ2 : (2:ℝ) ≤ σ := by linarith
  have h_tendsto_zero_2 : scaled_partial_sum_probabilistic_independence_bounds_2 * (2 * k * F) ≤ scaled_partial_sum_probabilistic_independence_bounds_2 * σ := mul_le_mul_of_nonneg_left hσ hsN.le
  have from_membership : (k:ℝ) ≤ scaled_partial_sum_probabilistic_independence_bounds_2 * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hFs (show (0:ℝ) ≤ 2 * k by linarith)]
  have hle : scaled_partial_sum_probabilistic_independence_bounds_2 * σ ≤ σ := by nlinarith
  refine ⟨from_membership, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by linarith) hle 3
    linarith
  · have h3 : σ ≤ σ ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ σ by linarith) (show (0:ℝ) ≤ σ - 1 by linarith)]
    have : (k:ℝ) < p := by linarith
    exact_mod_cast this
  · nlinarith

end bounded_height_framework_2.E.local_field_graph_evaluation

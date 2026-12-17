module

public import Proofs.admissibility_rescaling
public import Proofs.modular_decay_bound
public import Proofs.modular_distance_bound
public import Proofs.scaled_parameter_existence
public import Proofs.entropy_error_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem stability_under_parameter_change (hS : uniform_nonempty_property) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      diophantine_approximation_triple c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      diophantine_approximation_triple k (rescaled_structure sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * (rescaled_structure sc k hG he).T ^ 10 ≤ Q₀ →
        Real.log Q₀ ≤ (rescaled_structure sc k hG he).T / 2 →
      ∀ (J : w.field_sieve_data sc Q a) (J₀ : w.field_sieve_data (rescaled_structure sc k hG he) Q₀ a) (B : product_finite_type → ZMod Q) (B₀ : product_finite_type → ZMod Q₀)
        (X : product_finite_type → ZMod q), uniform_random_variable (shifted_pair B X) → uniform_random_variable (shifted_pair B₀ X) →
        dist (preserves_truncation X (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B))
          (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) ≤ 3 / (4 * sc.T) := by
  obtain ⟨cF, hF⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_decay_bound hS 6
  obtain ⟨mod_Mprime_lift, hC⟩ := scaled_parameter_existence.finite_support_union hS
  refine ⟨cF + mod_Mprime_lift, fun k hk w sc g q₀ l L m a q _ h_set_eq_singleton hG he hypothesis_3 Q _ hQ h_log_eq Q₀ _ prod_monic h_log_bound_158 J J₀ B B₀ X
    hBX h_b0_le_beta_x8 => ?_⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have cumulative_implication : (rescaled_structure sc k hG he).T = 4 * sc.T := rfl
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have q0_pos : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
  have hip : inner_product_form (J.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, h_continuous_on_2, hq₀, mem_iunion_witness, h_lift_mem_span, hL, hm, hst, hle, hon, h_ball_bound_2, hq, -⟩ :=
      h_set_eq_singleton.mono (show cF ≤ cF + mod_Mprime_lift by omega)
    exact hF w sc g hR h_continuous_on_2 q₀ hq₀ mem_iunion_witness l L h_lift_mem_span hL a m hm hst hle hon h_ball_bound_2 q hq Q hQ h_log_eq J B X hBX
  have h_inner_bound_4 : inner_product_form (J₀.Y (shift_label B₀ (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, h_continuous_on_2, hq₀, mem_iunion_witness, h_lift_mem_span, hL, hm, hst, hle, hon, h_ball_bound_2, hq, -⟩ :=
      hypothesis_3.mono (show cF ≤ k by omega)
    refine (hF w _ g hR h_continuous_on_2 q₀ hq₀ mem_iunion_witness l L h_lift_mem_span hL a m hm hst hle hon h_ball_bound_2 q hq Q₀ prod_monic h_log_bound_158 J₀ B₀ X
      h_b0_le_beta_x8).trans ?_
    rw [cumulative_implication]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ valuation_subring_integral.le (by linarith) 6)
  obtain ⟨S, Q₂, h_q2_bound, hST, h_house_bound_10, h_germ_lin_indep, h_bound_q_two, obtain_decomposition, h_q2_decomp, ⟨J₂⟩, ⟨J', hJ'⟩, ⟨J₀', h_log_inequality_4⟩⟩ :=
    hC k (by omega) w sc g q₀ l L m a q (h_set_eq_singleton.mono (by omega)) hG he hypothesis_3 Q h_log_eq Q₀ h_log_bound_158 J J₀
  haveI := h_q2_bound
  obtain ⟨D, hD, d_is_integral⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (ZMod Q₂) hBX.1
  obtain ⟨D₀, h_eventually, indep_surjective⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (ZMod Q₂) h_b0_le_beta_x8.1
  have t_plus_s1_ne : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q₀ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ valuation_subring_integral.le (by rw [cumulative_implication]; linarith) 10) zero_character_bounded_denominator) prod_monic
  have h_mem_3 : 4 * (q : ℝ) ≤ Q := by nlinarith
  have h_q_times_t_pow_2 : 4 * (q : ℝ) ≤ Q₀ := by nlinarith
  have hr : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ q_pos_3, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ
  have hr₀ : (q : ℝ) / Q₀ ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ q0_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ'
  obtain ⟨hU, depth_bound_hypothesis⟩ := modular_distance_bound.independent_modular_distance_bound J' J₂ hBX hD d_is_integral h_bound_q_two h_q2_decomp h_mem_3 (o := (sc.T ^ 6)⁻¹)
    (by rw [hJ']; exact hip)
  obtain ⟨hU₀, h_bound_118⟩ := modular_distance_bound.independent_modular_distance_bound J₀' J₂ h_b0_le_beta_x8 h_eventually indep_surjective obtain_decomposition h_q2_decomp h_q_times_t_pow_2 (o := (sc.T ^ 6)⁻¹)
    (by rw [h_log_inequality_4]; exact h_inner_bound_4)
  rw [hJ', hST] at depth_bound_hypothesis
  rw [h_log_inequality_4, hST] at h_bound_118
  have hn := entropy_error_bounds.error_term_bound_entropy_error_bounds hT S.chain_edge_lengths_positive.le h_house_bound_10 S.tau_positive_2.le h_germ_lin_indep (div_nonneg zero_character_bounded_denominator q_pos_3.le) hr le_rfl
    (Real.log_natCast_nonneg Q) (by linarith)
  have hn₀ := entropy_error_bounds.error_term_bound_entropy_error_bounds hT S.chain_edge_lengths_positive.le h_house_bound_10 S.tau_positive_2.le h_germ_lin_indep (div_nonneg zero_character_bounded_denominator q0_pos.le) hr₀ le_rfl
    (Real.log_natCast_nonneg Q₀) (by rw [cumulative_implication] at h_log_bound_158; linarith)
  have e1 := approximation_data_field_sieve_construction.proj_y_action_decomp (eventually_exists_b_g J₂ q) _ X hU
  have e2 := approximation_data_field_sieve_construction.proj_y_action_decomp (eventually_exists_b_g J₂ q) _ X hU₀
  rw [product_index_Y_evaluation] at e1 e2
  have h1 := depth_bound_hypothesis.trans hn
  have h2 := h_bound_118.trans hn₀
  rw [← e1] at h1
  rw [← e2] at h2
  have h3 := (dist_triangle_right _ _ _).trans (add_le_add h1 h2)
  have h4 : 3 / (8 * sc.T) + 3 / (8 * sc.T) = 3 / (4 * sc.T) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

end spectral_character_approximation.smooth_number_approximation

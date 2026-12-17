module

public import Proofs.zmod_tuple_bijections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

private theorem exists_prime_like_integer (c' : ℕ) {T Θ pairwise_ord_bounded : ℝ} (hΘ : 100 ≤ Θ)
    (house_pow_le_pow_house : Θ ^ (4000 * (c' + 1)) ≤ T) (hR : 1 ≤ pairwise_ord_bounded) (nonvanishing_log_representation : Real.log pairwise_ord_bounded ≤ Θ ^ 2) :
    ∃ Q : ℕ, 1 ≤ Q ∧ pairwise_ord_bounded * T ^ c' ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) / 2 := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have analytic_approx : 1 ≤ T := le_trans (one_le_pow₀ h_defect_lower_bound) house_pow_le_pow_house
  have valuation_subring_integral : 0 < T := by linarith
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_split_surjective : Θ ^ (2 * (c' + 1)) ≤ s := by
    have h1 : (Θ ^ (2 * (c' + 1))) ^ (2000 : ℕ) ≤ T := by
      rw [← pow_mul]; convert house_pow_le_pow_house using 2; ring
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    rw [hs]; convert h2 using 2; norm_num
  have homomorphism_lift_via_surjection : (4000 : ℝ) * (c' + 1) ≤ s := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 9999) (c' + 1)
    have lam_ge_hundred : (10000 : ℝ) ^ (c' + 1) ≤ Θ ^ (2 * (c' + 1)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    norm_num at hb
    have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    nlinarith
  have mf_height_exponent_bound : Θ ^ 2 ≤ s := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) h_split_surjective
  have h_log_card_bound_5 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
  have h_log_abs_norm : Real.log T = 2000 * Real.log s := by
    rw [hs, Real.log_rpow valuation_subring_integral]; ring
  have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  set B := s * (1 + 2000 * c') with hB
  set X := max (pairwise_ord_bounded * T ^ c') (Real.exp s) with hX
  have hX1 : 1 ≤ X := le_max_of_le_right (Real.one_le_exp hs0.le)
  have hXB : X ≤ Real.exp B := by
    refine max_le ?_ (Real.exp_le_exp.mpr (by nlinarith))
    have r_nonneg : 0 < pairwise_ord_bounded := by linarith
    have e1 : pairwise_ord_bounded * T ^ c' = Real.exp (Real.log pairwise_ord_bounded + c' * Real.log T) := by
      rw [Real.exp_add, Real.exp_log r_nonneg, Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
    rw [e1, Real.exp_le_exp, h_log_abs_norm]
    nlinarith
  have image_bound : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have card_lower_bound_5 : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X); linarith
  have q_pos_3 : (0 : ℝ) < ⌈X⌉₊ := by linarith
  refine ⟨⌈X⌉₊, ?_, le_trans (le_max_left _ _) image_bound, ?_, ?_⟩
  · exact_mod_cast (le_trans hX1 image_bound)
  · rw [← Real.log_exp s]
    exact Real.log_le_log (Real.exp_pos s) (le_trans (le_max_right _ _) image_bound)
  · have pfaffian_as_determinant_of_submatrix : T ^ (1 / 1000 : ℝ) = s ^ 2 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    have hl : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log 2 + B := by
      calc Real.log (⌈X⌉₊ : ℝ) ≤ Real.log (2 * Real.exp B) :=
            Real.log_le_log q_pos_3 (by linarith)
        _ = Real.log 2 + B := by rw [Real.log_mul (by norm_num) (Real.exp_pos B).ne', Real.log_exp]
    have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [pfaffian_as_determinant_of_submatrix]
    have hm := mul_le_mul_of_nonneg_left homomorphism_lift_via_surjection hs0.le
    nlinarith

theorem uniform_Q_existence (hH : uniform_nonempty_property) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    (∀ (α : is_norm_on_R2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.field_sieve_data sc Q (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))) →
    ∀ pairwise_ord_bounded : ℝ, 1 ≤ pairwise_ord_bounded → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∃ (Q : ℕ) (_ : NeZero Q), pairwise_ord_bounded * sc.T ^ c' ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
      Nonempty (∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc Q (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α)) := by
  refine ⟨0, 4000 * (c' + 1), ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS h_move_eq_2 pairwise_ord_bounded hR nonvanishing_log_representation
  obtain ⟨Q, h_q_plus_one_bound, hQR, hq_bound, h_log_bound_24⟩ := exists_prime_like_integer c' hS.hundred_le_Theta hS.theta_power_le_threshold hR nonvanishing_log_representation
  have : NeZero Q := ⟨by omega⟩
  have h_t_pos_2 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
  have h_log_q_bound_4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  exact ⟨Q, inferInstance, hQR, h_log_bound_24, ⟨fun α => (h_move_eq_2 α Q hq_bound h_log_q_bound_4).some⟩⟩

end spectral_character_approximation.Filter

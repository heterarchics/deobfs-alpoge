module
public import Proofs.sieve_parameter_constraints

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

open additive_combinatorics_sieve.CoefficientData

theorem constant_positive_additive_combinatorics_sieve_2 (B : ℕ) : 0 < ratio_b_plus_five B := by
  unfold ratio_b_plus_five
  positivity

theorem constant_at_least_one (B : ℕ) : 1 ≤ ratio_b_plus_five B := by
  unfold ratio_b_plus_five
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem constant_upper_bound_additive_combinatorics_sieve {B : ℕ} (hB : 2 ≤ B) : ratio_b_plus_five B ≤ 7 / 3 := by
  unfold ratio_b_plus_five
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem constant_positive_additive_combinatorics_sieve_3 (B : ℕ) : 0 < inverse_two_b_plus_two B := by
  unfold inverse_two_b_plus_two
  positivity

theorem formula_additive_combinatorics_sieve (B : ℕ) : ratio_b_plus_five B * (1 / (2 * ((B : ℝ) + 5))) = inverse_two_b_plus_two B := by
  unfold ratio_b_plus_five inverse_two_b_plus_two
  rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem constant_positive_additive_combinatorics_sieve_4 (B₁ : ℕ) : (0 : ℝ) < four_times_b_plus_one B₁ := by
  unfold four_times_b_plus_one
  positivity

theorem positive_additive_combinatorics_sieve (m : ℕ) {wd r : ℝ} (h_wd_eq : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < sieve_weight_factor m wd r B := by
  unfold sieve_weight_factor
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (mul_pos (mul_pos (mul_pos (constant_positive_additive_combinatorics_sieve_2 B) (constant_positive_additive_combinatorics_sieve_4 _)) hr) h_wd_eq) (by positivity)

theorem identity_additive_combinatorics_sieve (m : ℕ) {wd r : ℝ} (h_wd_eq : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    ratio_b_plus_five B * (2 * μ / sieve_weight_factor m wd r B) = 4 * B * (μ / (r * wd)) / four_times_b_plus_one (m_div_four_minus_one m) := by
  unfold sieve_weight_factor
  have hg := (constant_positive_additive_combinatorics_sieve_2 B).ne'
  have hW := (constant_positive_additive_combinatorics_sieve_4 (m_div_four_minus_one m)).ne'
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem max_gamma_invariance (γ e : ℝ) (N : ℕ) : iterate_step_gap_bounds.fold_list (max γ 0) e N = iterate_step_gap_bounds.fold_list γ e N := by
  unfold iterate_step_gap_bounds.fold_list
  rw [show iterate_step_gap_bounds.scaled_length (max γ 0) e = iterate_step_gap_bounds.scaled_length γ e from funext (max_gamma_zero γ e)]

theorem scaling_gamma (γ : ℝ) (B N i : ℕ) :
    ratio_b_plus_five B * iterate_step_gap_bounds.fold_list γ (1 / (2 * ((B : ℝ) + 5))) N i = iterate_step_gap_bounds.fold_list (ratio_b_plus_five B * γ) (inverse_two_b_plus_two B) N i := by
  rw [← formula_additive_combinatorics_sieve B, homogeneous_depth_threshold_counting_2 (constant_positive_additive_combinatorics_sieve_2 B)]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem log_one_plus_inv_times_eight_B_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) :=
  mul_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
                                  linarith))
    (by linarith [constant_positive_additive_combinatorics_sieve_3 B])

theorem decay_rate_upper_bound (k : ℕ) (lam μ : ℝ) : decay_rate_function k lam μ ≤ 1 - 2 * μ / lam := by
  unfold decay_rate_function
  have := min_le_left 1 (μ * k / lam)
  linarith

theorem sieve_sum_bounded_by_rescaled_weighted_log_sum (m k : ℕ) {wd r : ℝ} (h_wd_eq : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    sieve_sum_expression m k wd r μ i ≤ weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r * wd)) i := by
  unfold sieve_sum_expression weighted_log_sum_definition
  apply Finset.sum_le_sum
  intro B hB
  have hB1 : 1 ≤ B := le_trans (by norm_num) (Finset.mem_Icc.1 hB).1
  rw [mul_assoc, scaling_gamma]
  apply mul_le_mul_of_nonneg_left _ (log_one_plus_inv_times_eight_B_nonneg B)
  apply monotone_in_gamma_depth_threshold_counting _ _ _ i
  unfold clamped_ratio_minus_correction
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (decay_rate_upper_bound k (sieve_weight_factor m wd r B) μ) (constant_positive_additive_combinatorics_sieve_2 B).le
  rw [mul_sub, mul_one, identity_additive_combinatorics_sieve m h_wd_eq hr hB1] at h1
  exact h1

theorem sieve_sum_equals_rescaled_under_conditions {m k : ℕ} {wd r j₀ μ : ℝ} (h_wd_eq : 0 < wd) (hr : 0 < r) (norm_inv_two_real_le_one : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    sieve_sum_expression m k wd r μ i = weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r * wd)) i := by
  unfold sieve_sum_expression weighted_log_sum_definition
  apply Finset.sum_congr rfl
  intro B hB
  have etale_lifting_3 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) etale_lifting_3
  have b_le_approximation : B ≤ m_div_four_minus_one m := (Finset.mem_Icc.1 hB).2
  have is_homogeneous_2 := positive_additive_combinatorics_sieve m h_wd_eq hr hB1
  have hW : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by
    have h3 : 1 ≤ m / 4 := by unfold m_div_four_minus_one at b_le_approximation; omega
    have : four_times_b_plus_one (m_div_four_minus_one m) ≤ m := by
      unfold four_times_b_plus_one m_div_four_minus_one
      have := Nat.mul_div_le m 4
      omega
    exact_mod_cast this
  have h_pos_zero_two : sieve_weight_factor m wd r B ≤ μ * k := by
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast etale_lifting_3
    have hg := constant_upper_bound_additive_combinatorics_sieve etale_lifting_3
    have hg0 := (constant_positive_additive_combinatorics_sieve_2 B).le
    have h1 : sieve_weight_factor m wd r B ≤ 2 * ((m : ℝ) * wd) := by
      unfold sieve_weight_factor
      rw [div_le_iff₀ (by positivity)]
      have h_w_nonneg : (0 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m) := (constant_positive_additive_combinatorics_sieve_4 _).le
      have e1 : ratio_b_plus_five B * four_times_b_plus_one (m_div_four_minus_one m) ≤ 7 / 3 * m :=
        mul_le_mul hg hW h_w_nonneg (by norm_num)
      have e2 : ratio_b_plus_five B * four_times_b_plus_one (m_div_four_minus_one m) * r ≤ 7 / 3 * m * 2 :=
        mul_le_mul e1 norm_inv_two_real_le_one hr.le (by positivity)
      have g_inverse_lipschitz := mul_le_mul_of_nonneg_right e2 h_wd_eq.le
      have hmw : 0 ≤ (m : ℝ) * wd := by positivity
      have eventually_property_c_at_top := mul_le_mul_of_nonneg_left hB' hmw
      linarith
    have h2 : (k : ℝ) * j₀ ≤ k * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith
  have exists_orthogonal_nilpotent_element : min 1 (μ * k / sieve_weight_factor m wd r B) = 1 :=
    min_eq_left ((one_le_div is_homogeneous_2).2 h_pos_zero_two)
  have smear_eq_sum_elim : max (ratio_b_plus_five B * decay_rate_function k (sieve_weight_factor m wd r B) μ) 0 =
      clamped_ratio_minus_correction (m_div_four_minus_one m) B (μ / (r * wd)) := by
    unfold clamped_ratio_minus_correction decay_rate_function
    rw [exists_orthogonal_nilpotent_element]
    congr 1
    rw [show 2 * (1 : ℝ) - 1 - 2 * μ / sieve_weight_factor m wd r B = 1 - 2 * μ / sieve_weight_factor m wd r B by ring, mul_sub,
      mul_one, identity_additive_combinatorics_sieve m h_wd_eq hr hB1]
  rw [mul_assoc, scaling_gamma, ← max_gamma_invariance, smear_eq_sum_elim]

theorem sieve_sum_vanishes_for_small_mu {m k : ℕ} {wd r μ : ℝ} (h_wd_eq : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : sieve_sum_expression m k wd r μ i = 0 := by
  unfold sieve_sum_expression
  apply Finset.sum_eq_zero
  intro B hB
  have etale_lifting_3 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) etale_lifting_3
  have b_le_approximation : B ≤ m_div_four_minus_one m := (Finset.mem_Icc.1 hB).2
  have is_homogeneous_2 := positive_additive_combinatorics_sieve m h_wd_eq hr hB1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_pos_zero_two : 2 * (r * wd) ≤ sieve_weight_factor m wd r B := by
    unfold sieve_weight_factor
    have hB' : (0 : ℝ) < B := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hW : 4 * ((B : ℝ) + 1) ≤ four_times_b_plus_one (m_div_four_minus_one m) := by
      unfold four_times_b_plus_one
      have : (B : ℝ) ≤ m_div_four_minus_one m := by exact_mod_cast b_le_approximation
      push_cast
      linarith
    have hg := constant_at_least_one B
    have hrw : 0 < r * wd := mul_pos hr h_wd_eq
    have e1 : 4 * ((B : ℝ) + 1) ≤ ratio_b_plus_five B * four_times_b_plus_one (m_div_four_minus_one m) := by
      nlinarith [(constant_positive_additive_combinatorics_sieve_4 (m_div_four_minus_one m)).le]
    nlinarith
  have hneg : decay_rate_function k (sieve_weight_factor m wd r B) μ ≤ 0 := by
    unfold decay_rate_function
    have hm1 := min_le_right 1 (μ * k / sieve_weight_factor m wd r B)
    rcases le_or_gt μ 0 with h0 | h0
    · have e1 : μ * k / sieve_weight_factor m wd r B ≤ μ / sieve_weight_factor m wd r B := by
        apply div_le_div_of_nonneg_right _ is_homogeneous_2.le
        nlinarith
      have e2 : μ / sieve_weight_factor m wd r B ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 is_homogeneous_2.le
      have g_inverse_lipschitz : 2 * μ / sieve_weight_factor m wd r B = 2 * (μ / sieve_weight_factor m wd r B) := by ring
      linarith
    · have e1 : μ * k ≤ r * wd / 2 := by
        have h_k_pos : (0 : ℝ) < k := by linarith
        rw [le_div_iff₀ (by positivity), mul_comm] at hμ
        nlinarith
      have e2 : μ * k / sieve_weight_factor m wd r B ≤ 1 / 4 := by
        rw [div_le_iff₀ is_homogeneous_2]
        linarith
      have g_inverse_lipschitz : 0 ≤ 2 * μ / sieve_weight_factor m wd r B := div_nonneg (by linarith) is_homogeneous_2.le
      linarith
  have hle : ratio_b_plus_five B * decay_rate_function k (sieve_weight_factor m wd r B) μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (constant_positive_additive_combinatorics_sieve_2 B).le hneg
  rw [mul_assoc, scaling_gamma, nonpos_gamma_zero hle (constant_positive_additive_combinatorics_sieve_3 B).le]
  simp

theorem sieve_sum_expression_nonneg (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ sieve_sum_expression m k wd r μ i := by
  unfold sieve_sum_expression
  apply Finset.sum_nonneg
  intro B _
  exact mul_nonneg (mul_nonneg (log_one_plus_inv_times_eight_B_nonneg B) (constant_positive_additive_combinatorics_sieve_2 B).le) (nonneg_depth_threshold_counting_3 _ _ _ i)

theorem sieve_sum_expression_antitone_in_mu (m k : ℕ) (wd r μ : ℝ) : Antitone (sieve_sum_expression m k wd r μ) := by
  intro i j hij
  unfold sieve_sum_expression
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (antitone_depth_threshold_counting _ _ _ hij) (mul_nonneg (log_one_plus_inv_times_eight_B_nonneg B) (constant_positive_additive_combinatorics_sieve_2 B).le)

theorem sieve_sum_expression_measurable_in_mu (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => sieve_sum_expression m k wd r μ i := by
  unfold sieve_sum_expression
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (continuous_in_gamma _ _ _).comp
  unfold decay_rate_function
  fun_prop

end additive_combinatorics_sieve

module
public import Proofs.homogeneous_poly_approximation
public import Proofs.diophantine_approximation_bounds_7
public import Proofs.diophantine_height_inequality

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem log_bound_via_factorization {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : coprime_part a₀ y m * common_divisor_part a₀ y m = y.natAbs) (hc : common_divisor_part a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ negation_vector (coprime_part a₀ y m : ℤ) := by
  have y_pos : (0 : ℝ) < y := by exact_mod_cast hy
  have logHeight_nat_bound : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((coprime_part a₀ y m : ℕ) : ℝ) * (common_divisor_part a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, logHeight_nat_bound, abs_of_pos y_pos]
  have hc1 : common_divisor_part a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have h_gcd_le_abs_a0 : ((common_divisor_part a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← logHeight_nat_bound]
    exact_mod_cast hc1
  have hcpos : 0 < ((common_divisor_part a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (common_divisor_part a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR y_pos.ne
    · exact_mod_cast h0
  have u_pos : 0 < ((coprime_part a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (coprime_part a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR y_pos.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((coprime_part a₀ y m : ℕ) : ℝ) := by
    have : 0 < coprime_part a₀ y m := by exact_mod_cast u_pos
    exact_mod_cast this
  have hlu : negation_vector (coprime_part a₀ y m : ℤ) = Real.log ((coprime_part a₀ y m : ℕ) : ℝ) := by
    rw [negation_vector, Int.cast_natCast, abs_of_pos u_pos, max_eq_right hu1]
  have hensel_lift_result : Real.log y = Real.log ((coprime_part a₀ y m : ℕ) : ℝ) + Real.log ((common_divisor_part a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul u_pos.ne' hcpos.ne', hyR]
  have hlc : Real.log ((common_divisor_part a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos h_gcd_le_abs_a0
  rw [hlu]
  linarith

theorem log_ratio_bound_by_gcd {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : residual_part a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / residual_part a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (residual_part a₀ y m) := by
  have logHeight_nat_bound : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have h_sqrt_pos_2 : 0 < residual_part a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have pos_power_term : 0 < m.natAbs / residual_part a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have q_ne_zero_x : ((residual_part a₀ y m : ℕ) : ℝ) * ((m.natAbs / residual_part a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, logHeight_nat_bound]
  have quotient_bound : ((m.natAbs / residual_part a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← logHeight_nat_bound]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have h_rs_bound : (0 : ℝ) < (residual_part a₀ y m : ℕ) := by exact_mod_cast h_sqrt_pos_2
  have ratio_pos_3 : (0 : ℝ) < ((m.natAbs / residual_part a₀ y m : ℕ) : ℝ) := by exact_mod_cast pos_power_term
  have h1 : Real.log |(m : ℝ)| = Real.log ((residual_part a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs / residual_part a₀ y m : ℕ) : ℝ) := by
    rw [← q_ne_zero_x, Real.log_mul h_rs_bound.ne' ratio_pos_3.ne']
  have h2 : Real.log ((m.natAbs / residual_part a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log ratio_pos_3 quotient_bound
  linarith

set_option maxHeartbeats 400000 in
theorem chain_of_implications_main_diophantine_approximation_bounds_3 : chain_of_implications_diophantine_approximation_bounds_3 := by
  intro hM hS hT hE hFG h_defect_term_2 n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF f_ten_is_top x y hx hy hxy hxH h_witness_17 hm h_final_hypothesis
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, eval_two_var F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, h_half_dim⟩ : ∃ m : ℤ, eval_two_var F x y = m := ⟨_, rfl⟩
  have a0_ne_zero : a₀ ≠ 0 := ha₀ ▸ f_ten_is_top
  have hm' : m ≠ 0 := h_half_dim ▸ hm
  by_contra hcon
  push Not at hcon
  rw [h_half_dim] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, contrapositive_vanishing_witt_vector, quadratic_form_real_part_nonnegativity, _, hhk, h_quadratic_form_prop, hdk, hrk, h_intro_var_54, hdt, norm_inv_two_real_le_one, _, beta_is_root, h_extra_bound_4, _⟩ := hG'
  have from_membership : 1 ≤ k := by omega
  have transfer_prop_a : 2 ≤ k := by omega
  have d_le_k : d ≤ k := by omega
  have rename_in_kernel : r ^ 2 + 1 ≤ k := by linarith
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_k_le_d : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  have h_k_plus_e_le_k : ((K : ℝ) + e) ≤ k := by exact_mod_cast h_quadratic_form_prop
  have h_lower_bound_6 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast contrapositive_vanishing_witt_vector
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact f_ten_is_top (by simp [eval_two_var])
  have complexification_tensor_lift : 1 ≤ continuity_law_structure F := nonzero_poly_lower_bound hF0
  obtain ⟨antisymmetric_bilinear_form, h_bilinear_form_3⟩ : ∃ antisymmetric_bilinear_form : ℝ, antisymmetric_bilinear_form = Real.log (continuity_law_structure F) := ⟨_, rfl⟩
  have log_nonneg_10 : 0 ≤ antisymmetric_bilinear_form := h_bilinear_form_3 ▸ Real.log_nonneg complexification_tensor_lift
  obtain ⟨H, h_diff_on_ball_4⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h_diff_on_ball_4] at h_final_hypothesis hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h_remaining_18 : H ≤ x := h_diff_on_ball_4 ▸ min_le_left _ _
  have h_elimination_bound : H ≤ y := h_diff_on_ball_4 ▸ min_le_right _ _
  have one_le_h : 1 ≤ H := h_diff_on_ball_4 ▸ le_min hx1 hy1
  have h_alg_indep_apply : 0 < H := by linarith
  have h_x_le_bound : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_diff_on_ball_4, h2]
      nlinarith
    · rw [h_diff_on_ball_4, h2]
      exact h1
  have h_witness_9 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast h_witness_17
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_diff_on_ball_4, h2]
      exact h1
    · rw [h_diff_on_ball_4, h2]
      nlinarith
  obtain ⟨scaled_square_minus_linear_minus_one, h_scaled_log_h⟩ : ∃ scaled_square_minus_linear_minus_one : ℝ, scaled_square_minus_linear_minus_one = Real.log H := ⟨_, rfl⟩
  rw [← h_scaled_log_h] at h_final_hypothesis hcon
  unfold aux_j0qk at h_final_hypothesis
  push_cast at h_final_hypothesis
  rw [← h_bilinear_form_3] at h_final_hypothesis
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at h_final_hypothesis
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * antisymmetric_bilinear_form = (k : ℝ) * k * antisymmetric_bilinear_form + 2 * k * antisymmetric_bilinear_form + antisymmetric_bilinear_form := by rw [hcd]; ring
  have h_pair_elim : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have j0_nontrivial : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have height_sum_bound_3 : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 j0_nontrivial
  have one_minus_eps_commutes_with_ad : (Q : ℝ) * antisymmetric_bilinear_form * 1 ≤ Q * antisymmetric_bilinear_form * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg h_log_height_nonneg_2 log_nonneg_10)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg h_log_height_nonneg_2 hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * antisymmetric_bilinear_form := mul_nonneg (mul_nonneg j0_nontrivial hc0) log_nonneg_10
  have hn3 : (0 : ℝ) ≤ Q * c * antisymmetric_bilinear_form := mul_nonneg (mul_nonneg h_log_height_nonneg_2 hc0) log_nonneg_10
  have h_n_ge_four : (0 : ℝ) ≤ c * antisymmetric_bilinear_form := mul_nonneg hc0 log_nonneg_10
  have filtration_weight : (0 : ℝ) ≤ J₀ * c := mul_nonneg j0_nontrivial hc0
  have h_det_norm_lower_bound : c * (1 + antisymmetric_bilinear_form) ≤ scaled_square_minus_linear_minus_one := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ scaled_square_minus_linear_minus_one := by linarith
  have hQl : (Q : ℝ) * antisymmetric_bilinear_form ≤ scaled_square_minus_linear_minus_one := by linarith
  have scaled_expr_ge_one : 1 ≤ scaled_square_minus_linear_minus_one := by linarith
  have h_pos_scaled : 0 < scaled_square_minus_linear_minus_one := by linarith
  have antisym_form_nonneg : (0 : ℝ) ≤ (k : ℝ) * k * antisymmetric_bilinear_form := by positivity
  have h_k_bound : (k : ℝ) * k + 2 * k * antisymmetric_bilinear_form ≤ scaled_square_minus_linear_minus_one := by linarith
  have form_le_k_form : antisymmetric_bilinear_form ≤ (k : ℝ) * antisymmetric_bilinear_form := le_mul_of_one_le_left log_nonneg_10 (by exact_mod_cast from_membership)
  have h_log_nonneg_19 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have log_d_plus_two_nonneg : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h_log_finrank_le : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → negation_vector v ≤ Real.log ((d : ℝ) + 2) + scaled_square_minus_linear_minus_one := by
    intro v hv1 h_bounded_growth
    have cons_le_sum_pairs : (0 : ℝ) < v := by linarith
    have h_v_ne_zero_2 : v ≠ 0 := by exact_mod_cast cons_le_sum_pairs.ne'
    have modular_difference_expression_derivative : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.log_eq_real_log_abs h_v_ne_zero_2, abs_of_pos cons_le_sum_pairs, h_scaled_log_h, ← Real.log_mul modular_difference_expression_derivative h_alg_indep_apply.ne']
    exact Real.log_le_log cons_le_sum_pairs h_bounded_growth
  have scaled_bound_2 : ∀ v : ℤ, H ≤ (v : ℝ) → scaled_square_minus_linear_minus_one ≤ negation_vector v := by
    intro v boolean_component_weight
    have cons_le_sum_pairs : (0 : ℝ) < v := by linarith
    have h_v_ne_zero_2 : v ≠ 0 := by exact_mod_cast cons_le_sum_pairs.ne'
    rw [Liouville.log_eq_real_log_abs h_v_ne_zero_2, abs_of_pos cons_le_sum_pairs, h_scaled_log_h]
    exact Real.log_le_log h_alg_indep_apply boolean_component_weight
  have rank_subset_le := h_log_finrank_le x hx1 h_x_le_bound
  have hensel_lift_result := h_log_finrank_le y hy1 h_witness_9
  have h_lhs_eq := scaled_bound_2 x h_remaining_18
  have h_obtained_cond2 := scaled_bound_2 y h_elimination_bound
  obtain ⟨J, matrix_j_def⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one := ⟨_, rfl⟩
  have j_squared_eq_neg_one : 0 < J := by
    rw [matrix_j_def]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h_pos_scaled
  have conjecture_main_2 : J / 4 = ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one := by rw [matrix_j_def]; ring
  have scaled_sq_le_j : scaled_square_minus_linear_minus_one ≤ J := by
    have := mul_nonneg moller_character_formula h_pos_scaled.le
    rw [matrix_j_def]; linarith
  obtain ⟨lam, h_lam_lt_dim⟩ : ∃ lam : ℝ, lam = scaled_square_minus_linear_minus_one / J := ⟨_, rfl⟩
  obtain ⟨s, theorem_aux⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [theorem_aux]; positivity
  have h_lam_nonneg : 0 ≤ lam := by
    rw [h_lam_lt_dim]
    exact div_nonneg h_pos_scaled.le j_squared_eq_neg_one.le
  obtain ⟨w, h_wd_eq⟩ : ∃ w : ℝ, w = s * scaled_square_minus_linear_minus_one := ⟨_, rfl⟩
  have h_scaled_eq : ((K : ℝ) + e) * w = scaled_square_minus_linear_minus_one := by
    rw [h_wd_eq, theorem_aux]
    field_simp
  have hw0 : 0 ≤ w := by rw [h_wd_eq]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + antisymmetric_bilinear_form) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + antisymmetric_bilinear_form)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right h_k_plus_e_le_k hw0
      linarith
    exact le_of_mul_le_mul_left h1 transition_matrix_existence
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, lm_eq_log_abs_m⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have neg_vec_bound_2 : negation_vector m = lm := by rw [lm_eq_log_abs_m]; exact Liouville.log_eq_real_log_abs hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have v_lm_nonneg : 0 ≤ lm := lm_eq_log_abs_m ▸ Real.log_nonneg hm1
  have h_lm_bound_2 : lm ≤ antisymmetric_bilinear_form + d * Real.log ((d : ℝ) + 2) + d * scaled_square_minus_linear_minus_one := by
    have h_log_height_nonneg_4 : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact h_x_le_bound
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact h_witness_9
    have h1 := homogeneous_poly_eval_bound_diophantine_approximation_bounds_3 hF.1 hxa hya
    rw [h_half_dim] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos complexification_tensor_lift).ne' (pow_pos h_log_height_nonneg_4 _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' h_alg_indep_apply.ne'] at h2
    rw [lm_eq_log_abs_m, h_bilinear_form_3, h_scaled_log_h]
    linarith
  have h_dim_bound_3 : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) transition_matrix_existence.le
  have log_mul_bound : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left h_log_nonneg_19 moller_character_formula
  have lm_bound : lm ≤ ((d : ℝ) + 1) * scaled_square_minus_linear_minus_one := by linarith
  have h_lm_bound : lm ≤ J / 4 := by rw [conjecture_main_2]; linarith
  have lm_bound_2 : lm ≤ d * (1 + s) * scaled_square_minus_linear_minus_one := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + antisymmetric_bilinear_form)) ≤ d * w := mul_le_mul_of_nonneg_left hwk moller_character_formula
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this moller_character_formula
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * antisymmetric_bilinear_form := by positivity
    have h4 : antisymmetric_bilinear_form ≤ d * antisymmetric_bilinear_form := le_mul_of_one_le_left log_nonneg_10 moller_column_decomposition
    have h5 : d * (1 + s) * scaled_square_minus_linear_minus_one = d * scaled_square_minus_linear_minus_one + d * w := by rw [h_wd_eq]; ring
    rw [h5]
    linarith
  have valuation_bound_submodule_2 : 0 ≤ defect_sum (n - 1) m := by
    unfold defect_sum
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have h_nonneg_diff : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg h_pos_scaled
    linarith
  have h_le_min : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have degree_bound : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast beta_is_root
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right h_le_min hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have h_red : (n : ℝ) / r * lm ≤ β / 2 * scaled_square_minus_linear_minus_one := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * scaled_square_minus_linear_minus_one) :=
      mul_le_mul_of_nonneg_left lm_bound (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * scaled_square_minus_linear_minus_one) = (n : ℝ) / r * ((d : ℝ) + 1) * scaled_square_minus_linear_minus_one := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 h_pos_scaled.le
    linarith
  obtain ⟨la, interpolation_eq_sum⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have imaginary_part_inequality : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs a0_ne_zero
    exact_mod_cast this
  have h_a_le_l : |(a₀ : ℝ)| ≤ continuity_law_structure F := by
    have h1 := homogeneous_poly_eval_bound_diophantine_approximation_bounds_3 (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have h_la_ne_zero : 0 ≤ la := interpolation_eq_sum ▸ Real.log_nonneg imaginary_part_inequality
  have la_in_lattice : la ≤ antisymmetric_bilinear_form := by rw [interpolation_eq_sum, h_bilinear_form_3]; exact Real.log_le_log (lt_of_lt_of_le one_pos imaginary_part_inequality) h_a_le_l
  have hla : 2 * (k : ℝ) * la ≤ scaled_square_minus_linear_minus_one := by
    have h1 : (k : ℝ) * la ≤ k * antisymmetric_bilinear_form := mul_le_mul_of_nonneg_left la_in_lattice transition_matrix_existence.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  obtain ⟨hu, hcd, h_integrality_5, integrality_iff_real_cast, _⟩ := hS a₀ y m a0_ne_zero hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [h_half_dim]; exact h2))
  obtain ⟨lie_subalgebra_from_embedding, h_lie_subalgebra_eq⟩ : ∃ lie_subalgebra_from_embedding : ℝ, lie_subalgebra_from_embedding = negation_vector ((coprime_part a₀ y m : ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : scaled_square_minus_linear_minus_one - la ≤ lie_subalgebra_from_embedding := by
    have h1 := log_bound_via_factorization a0_ne_zero hy hu hcd
    have scaled_sq_le_log : scaled_square_minus_linear_minus_one ≤ Real.log y := by rw [h_scaled_log_h]; exact Real.log_le_log h_alg_indep_apply h_elimination_bound
    rw [h_lie_subalgebra_eq]
    rw [← interpolation_eq_sum] at h1
    linarith
  clear hu
  obtain ⟨G, h_log_height_bound_17⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (filtered_prime_power r i a₀ y m) := ⟨_, rfl⟩
  have lm_minus_la_le_log : lm - la ≤ Real.log (residual_part a₀ y m) := by
    rw [lm_eq_log_abs_m, interpolation_eq_sum]
    exact log_ratio_bound_by_gcd a0_ne_zero hm' h_integrality_5 integrality_iff_real_cast
  have has_deriv_g : lm - la - (d - κ) * scaled_square_minus_linear_minus_one + 3 / 2 * β * scaled_square_minus_linear_minus_one ≤ G := by
    have h1 := hFG hT n r a₀ y m norm_inv_two_real_le_one hnr (by omega) hm'
    rw [← lm_eq_log_abs_m, ← h_log_height_bound_17] at h1
    linarith
  obtain ⟨h_diag_bound, h_height_ineq⟩ := height_inequality_with_parameters h_defect_term_2 hG h_pos_scaled matrix_j_def h_lam_lt_dim theorem_aux h_la_ne_zero hla v_lm_nonneg lm_bound_2 hlu has_deriv_g
  obtain ⟨h_gamma_bound_4, h_height_ineq_2⟩ := height_inequality_simplified hG h_pos_scaled h_lhs_eq h_obtained_cond2 matrix_j_def h_lam_lt_dim theorem_aux
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * scaled_square_minus_linear_minus_one := le_mul_of_one_le_right (by linarith) scaled_expr_ge_one
  have hxJ : negation_vector x ≤ J / 4 := by rw [conjecture_main_2]; linarith
  have h_alg_map_mem_2 : negation_vector y ≤ J / 4 := by rw [conjecture_main_2]; linarith
  have cardinality_bound_3 : negation_vector (eval_two_var F x y) ≤ J / 4 := by rw [h_half_dim, neg_vec_bound_2]; exact h_lm_bound
  have hzJ : ∀ l, negation_vector (evaluation_point_diophantine_approximation_bounds_3 r F x y l) ≤ J / 4 := valuation_bound_of_eval hM hS hT hE hF.1 f_ten_is_top hy hxy hm norm_inv_two_real_le_one hxJ h_alg_map_mem_2 cardinality_bound_3
  have h_one_le_j : negation_vector (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.valuation_unit_eq_zero (by norm_num)]
    linarith
  have h_neg_bound_2 : ∀ j f, negation_vector (eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [weight_polynomials] using hzJ (Sum.inl 3)
      · simpa [weight_polynomials] using h_one_le_j
    · simpa [weight_polynomials] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [weight_polynomials] using hzJ (Sum.inl 0)
      · simpa [weight_polynomials] using hzJ (Sum.inl 1)
    · simpa [weight_polynomials] using h_one_le_j
  obtain ⟨D, hD0, h_analytic_5, h_nonneg_product_7⟩ := hN F hF f_ten_is_top
  have omega1_relation : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have h_neg_bound : negation_vector m ≤ J / 4 := by rw [neg_vec_bound_2]; exact h_lm_bound
  have rho_edge_bound : negation_vector (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.log_mul_subadditive (x * y * m) D
    have h2 := Liouville.log_mul_subadditive (x * y) m
    have h3 := Liouville.log_mul_subadditive x y
    have h_k_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
    have degree_le_2 : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left h_k_ge_one transition_matrix_existence.le
    have h_neg_vec_le_scaled : negation_vector D ≤ scaled_square_minus_linear_minus_one := by
      rw [← h_bilinear_form_3] at h_analytic_5
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast transfer_prop_a) j_squared_eq_neg_one.le
    linarith
  have sum_abs_nonneg : ∑ f : index_type_diophantine_approximation_bounds_3 (r ^ 2 + 1), ((exponent_function_diophantine_approximation_bounds_3 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (negation_vector (eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) 0 f)) / J) = (K * lie_subalgebra_from_embedding + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((exponent_function_diophantine_approximation_bounds_3 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (negation_vector (eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (filtered_prime_power r i a₀ y m)) := by
      intro i
      have hpos := eval_positive hM hS hF.1 f_ten_is_top hx hy hxy hm 0 (Sum.inr i)
      have homogeneous_form_eval_diophantine_approximation_main_2 : eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) 0 (Sum.inr i)) =
          (filtered_prime_power r i a₀ y m : ℤ) := by
        simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3, ha₀, h_half_dim]
      rw [homogeneous_form_eval_diophantine_approximation_main_2] at hpos ⊢
      have h_has_fderiv_3 : (0 : ℝ) < ((filtered_prime_power r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.log_eq_real_log_abs hpos.ne', Int.cast_natCast, abs_of_pos h_has_fderiv_3]
      simp only [exponent_function_diophantine_approximation_bounds_3, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (filtered_prime_power r i a₀ y m)),
      ← h_log_height_bound_17]
    have h0 : eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (coprime_part a₀ y m : ℤ) := by
      simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3, ha₀, h_half_dim]
    rw [h0, ← h_lie_subalgebra_eq]
    simp only [exponent_function_diophantine_approximation_bounds_3, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have h_sum_bound_19 : ∑ f : index_type_diophantine_approximation_bounds_3 (r ^ 2 + 1), ((exponent_function_diophantine_approximation_bounds_3 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (negation_vector (eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (negation_vector x / J) + ((3 * h : ℕ) : ℝ) * (negation_vector y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [exponent_function_diophantine_approximation_bounds_3, weight_polynomials, evaluation_point_diophantine_approximation_bounds_3]
  obtain ⟨τ, h_mid⟩ : ∃ τ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) → ℝ, τ = fun l => negation_vector (evaluation_point_diophantine_approximation_bounds_3 r F x y l) / J := ⟨_, rfl⟩
  have h_entropy_bound_11 : ∀ l, τ l * J = negation_vector (evaluation_point_diophantine_approximation_bounds_3 r F x y l) := fun l => by rw [h_mid, div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_mid]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) j_squared_eq_neg_one.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := h_intro_var_54
  obtain ⟨p, hp, h_mem_filter_snd, hkp, h_homogeneous_in_set⟩ := hC J (evaluation_point_diophantine_approximation_bounds_3 r F x y) (constraint_polynomials_diophantine_approximation_bounds_3 F (r ^ 2 + 1)) (weight_polynomials (r ^ 2 + 1))
    (exponent_function_diophantine_approximation_bounds_3 (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (gamma_sequence (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / scaled_square_minus_linear_minus_one))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(h_entropy_bound_11 l).ge, le_of_mul_le_mul_right (by rw [h_entropy_bound_11 l]; linarith [hzJ l]) j_squared_eq_neg_one⟩)
    (fun i => ⟨homogeneous_poly_approximation_bound hF.1 d_le_k rename_in_kernel transfer_prop_a complexification_tensor_lift (by rw [← h_bilinear_form_3]; linarith) i,
      homogeneous_poly_eval_root hM hS hT hE hF.1 f_ten_is_top hy hxy hm norm_inv_two_real_le_one i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨general_approximation_bound from_membership j_squared_eq_neg_one.le 0 f, ?_, eval_positive hM hS hF.1 f_ten_is_top hx hy hxy hm 0 f,
          h_neg_bound_2 0 f⟩, pairwise_coprime_evaluations hS hT hE hxy hm norm_inv_two_real_le_one 0, h_diag_bound, le_of_le_of_eq h_height_ineq sum_abs_nonneg.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨general_approximation_bound from_membership j_squared_eq_neg_one.le _ f, ?_, eval_positive hM hS hF.1 f_ten_is_top hx hy hxy hm _ f,
          h_neg_bound_2 _ f⟩, pairwise_coprime_evaluations hS hT hE hxy hm norm_inv_two_real_le_one _, h_gamma_bound_4, le_of_le_of_eq h_height_ineq_2 h_sum_bound_19.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    omega1_relation rho_edge_bound
  have obtain_result : ∀ l, τ l = negation_vector (evaluation_point_diophantine_approximation_bounds_3 r F x y l) / J := fun l => by rw [h_mid]
  have log_height_division_bound : ∀ a c : ℝ, a ≤ c * scaled_square_minus_linear_minus_one → a / J ≤ c * lam := fun a c h => by
    rw [h_lam_lt_dim, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h j_squared_eq_neg_one.le
  have group_action_jet_smoothness : Real.log ((d : ℝ) + 2) ≤ s * scaled_square_minus_linear_minus_one := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * antisymmetric_bilinear_form := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← h_wd_eq]
    linarith
  have norm_nonneg_z : evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inl 0) = x := rfl
  have coordinate_satisfies_H : evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inl 1) = y := rfl
  have hz2 : evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inl 2) = m := h_half_dim
  have h_sum_elim : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [obtain_result, norm_nonneg_z]
    exact log_height_division_bound _ _ (by linarith)
  have h_tau_ne_zero : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [obtain_result, coordinate_satisfies_H]
    exact log_height_division_bound _ _ (by linarith)
  have result_component : τ (Sum.inl 2) ≤ lm / scaled_square_minus_linear_minus_one * lam := by
    have h1 : lm / scaled_square_minus_linear_minus_one * lam = lm / J := by
      rw [h_lam_lt_dim]
      field_simp
    rw [obtain_result, hz2, neg_vec_bound_2, h1]
  have h_ratio_bound_3 : lm / scaled_square_minus_linear_minus_one ≤ d * (1 + s) := by
    rw [div_le_iff₀ h_pos_scaled]
    linarith
  obtain ⟨P, hP, h_ideal_neq⟩ := h_nonneg_product_7 x y hx hy hxy hm p hp hkp (by rw [h_half_dim]; exact h_mem_filter_snd) lam s (lm / scaled_square_minus_linear_minus_one) τ h_lam_nonneg hs0 (div_nonneg v_lm_nonneg h_pos_scaled.le)
    h_ratio_bound_3 g_nonzero_tau h_sum_elim h_tau_ne_zero result_component
  exact h_ideal_neq (h_homogeneous_in_set P hP)

end bounded_height_framework.diophantine_approximation_bounds_2

module
public import Proofs.sieve_parameter_constraints

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace additive_combinatorics_sieve.smooth_weight_sieve

theorem counting_hypothesis_monotone {κ infinite_place_coefficient_data : ℕ} {ω : prime_weight_structure} {m : ℕ} {ℓ S wd : ℝ} {q : ℕ} (hS : 1 ≤ S)
    (hw : 1 ≤ wd) (hm : 1 ≤ (m : ℝ)) (hκ : infinite_place_coefficient_data ≤ κ) (h : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd 1 q) :
    sieving_condition_additive_combinatorics_sieve infinite_place_coefficient_data ω m ℓ S wd 1 q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun P hP => le_trans ?_ (h1 P hP), h2⟩
  have exponential_inverse_for_level_two : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le exponential_inverse_for_level_two hw
  have hx : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hκ) (by positivity)

theorem consequences_of_relation_hR {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    1 ≤ S ∧ 1 ≤ wd ∧ (1 : ℝ) ≤ m ∧ 1 ≤ 200 * ℓ ∧ (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((m : ℝ) ^ 30)⁻¹ ≤ 1 ∧
      10 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ≤ S ^ 3 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ G → (x + S ^ 31) ^ 2 ≤ ω.Λ) ∧
      ∀ q : ℕ, sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd 1 q → Real.log q ≤ (m : ℝ) * ℓ ^ 2 ∧ 0 ≤ Real.log q ∧ Real.log q ≤ S ∧
        ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
  have h_one_le_pow_19 : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) h_one_le_pow_19
  have hm0 : (0 : ℝ) < m := by linarith
  have local_smoothness : (m : ℝ) ^ (40 * κ) ≤ S := hR.s_lower_bound_2
  have h_intro_var_68 : ∀ j ≤ 40 * κ, (m : ℝ) ^ j ≤ S := fun j hj => le_trans (pow_le_pow_right₀ hm hj) local_smoothness
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm) local_smoothness
  have coord_i_le_k_sq : 1 ≤ g.exponential_eta L := by
    unfold Parameters.exponential_eta
    exact Real.one_le_exp (by have := g.h_eta_pos_3; positivity)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 coord_i_le_k_sq)) hR.eta_power_le_beta
  have sieve_bound_2 : 1 ≤ g.beta_times_exponential L := by
    unfold Parameters.beta_times_exponential
    exact one_le_mul_of_one_le_of_one_le hβ coord_i_le_k_sq
  have h_wd_eq : 1 ≤ wd := le_trans (one_le_mul_of_one_le_of_one_le sieve_bound_2 (one_le_pow₀ hm)) hR.h_eta_bound_5
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) h_wd_eq
  have hA : ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 := by
    push_cast
    exact hR.infl_bound_via_A
  have h_poly_coeff_nonneg : 0 ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have h_m_le_12 : 0 < (m : ℝ) ^ 12 := by positivity
  have h_linear_bound_2 : 40 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
    have e : (m : ℝ) ^ 13 = m * m ^ 12 := by ring
    rw [e]
    nlinarith
  have h_s_le_w : (m : ℝ) ^ 13 ≤ S := h_intro_var_68 13 (by omega)
  have hA2 : ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ h_poly_coeff_nonneg hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h_one_le_l : 1 ≤ 200 * ℓ := by linarith [hR.ell_lower_bound_2]
  refine ⟨hS1, h_wd_eq, hm, h_one_le_l, by nlinarith, ?_, inv_le_one_of_one_le₀ (one_le_pow₀ hm), ?_, ?_, ?_⟩
  · have h_sq_le_pow4 : (8 : ℝ) ≤ (m : ℝ) ^ 24 := le_trans (by linarith) (le_self_pow₀ hm (by norm_num))
    have t_pow_bound_2 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have e : (m : ℝ) ^ 30 = (m : ℝ) ^ 6 * (m : ℝ) ^ 24 := by ring
      have reduction_coordinate_height_dichotomy : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
      rw [e]
      nlinarith
    have hS' : 1 / S ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [hR.main_hypothesis_implies_ultrafilter_growth.1])
    linarith
  · have det_diophantine : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
    nlinarith
  · intro x hx0 h_g_def_2
    obtain ⟨lam_ge_hundred, scaled_lambda_le_2, -, h_finrank_bound_6⟩ := hR.main_hypothesis_implies_ultrafilter_growth
    have h_cubed_le_g : S ^ 31 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) scaled_lambda_le_2
    have h_s_upper_bound : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) scaled_lambda_le_2
    have h_implication_3 : 4 ≤ G := by linarith
    have s_pow_nonneg : 0 ≤ S ^ 31 := by positivity
    calc (x + S ^ 31) ^ 2 ≤ (2 * G) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * G ^ 2 := by ring
      _ ≤ G ^ 3 := by nlinarith [sq_nonneg G]
      _ ≤ G ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ ω.Λ := h_finrank_bound_6
  · intro q hq
    obtain ⟨h1, h2⟩ := hq
    have nonneg_l : 0 ≤ ℓ := by linarith [hR.ell_lower_bound_2]
    have h_p_adic_exp : ℓ ≤ m := by
      have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h_one_le_l (by omega)
      linarith [hR.power_bound_3]
    have nonvanishing_log_representation : (m : ℝ) * ℓ ^ 2 ≤ S := by
      have h3 : (m : ℝ) ^ 3 ≤ S := h_intro_var_68 3 (by omega)
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ nonneg_l h_p_adic_exp 2
      have e : (m : ℝ) ^ 3 = m * m ^ 2 := by ring
      nlinarith
    refine ⟨h2, Real.log_natCast_nonneg q, le_trans h2 nonvanishing_log_representation, fun P hP => ?_⟩
    have hb : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS1
    have h_scaled_bound_8 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
    have v_le_bound_expr : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
      calc 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
            rw [mul_pow]
            have : (4 : ℝ) ≤ 4 ^ 20 := by norm_num
            nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 20]
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) h_scaled_bound_8 20
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := pow_le_pow_right₀ hb (by omega)
    have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ 1 := by positivity
    calc 4 * (P : ℝ) ^ 1 * S ^ 20 = (P : ℝ) ^ 1 * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ 1 * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := mul_le_mul_of_nonneg_left v_le_bound_expr hP0
      _ ≤ q := h1 P hP

theorem consequences_of_relation_hR_part2 {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    (10 : ℝ) ^ 6 ≤ m ∧ 0 ≤ ℓ ∧ 200 * ℓ ≤ m ∧ 1 ≤ 200 * ℓ ∧ (m : ℝ) ^ 6 ≤ ((2 ^ h : ℕ) : ℝ) ∧
      ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 ∧ (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 2 * wd ∧
      (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G ∧ S ^ 31 ≤ (m : ℝ) ^ 2 * wd ∧ 0 < g.η ∧
      g.η ≤ ((m : ℝ) ^ 40)⁻¹ ∧ (m : ℝ) ^ 30 ≤ S ∧ 1 ≤ S := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.ell_lower_bound_2
  have h_n0_lower : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_p_adic_exp : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_n0_lower (by omega)) hR.power_bound_3
  have h_chart_def : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.s_lower_bound_2
  have coord_i_le_k_sq : 1 ≤ g.exponential_eta L := by
    unfold Parameters.exponential_eta
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_3.le)
  have hβ : S ^ 31 ≤ g.β := by
    calc S ^ 31 ≤ S ^ κ := pow_le_pow_right₀ hS1 hκ
      _ ≤ (S * g.exponential_eta L) ^ κ := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) coord_i_le_k_sq
      _ ≤ g.β := hR.eta_power_le_beta
  have s_pow_nonneg : 1 ≤ S ^ 31 := one_le_pow₀ hS1
  have sieve_bound_2 : S ^ 31 ≤ g.beta_times_exponential L := by
    unfold Parameters.beta_times_exponential
    exact le_trans hβ (le_mul_of_one_le_right g.beta_pos_x.le coord_i_le_k_sq)
  have house_pow_le_pow_house : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
  have h_wd_eq : S ^ 31 * (m : ℝ) ^ (40 * κ + 2) ≤ wd :=
    le_trans (mul_le_mul_of_nonneg_right sieve_bound_2 (by positivity)) hR.h_eta_bound_5
  have exponential_inverse_for_level_two : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_nonneg_val_2 : 0 ≤ wd := le_trans (by positivity) h_wd_eq
  have hwa : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_nonneg_val_2 exponential_inverse_for_level_two
  refine ⟨hm, by linarith, h_p_adic_exp, h_n0_lower, ?_, ?_, ?_, hR.h_bound_5, ?_, g.h_eta_pos_3, hR.eta_bound_5, ?_, hS1⟩
  · rw [h_chart_def]; exact hR.bound_A_jR_ge_R
  · rw [h_chart_def]; exact hR.infl_bound_via_A
  · calc (m : ℝ) ^ 5 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
      _ ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_left (by positivity) s_pow_nonneg
      _ ≤ wd := h_wd_eq
      _ ≤ _ := hwa
  · calc S ^ 31 ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_right (by positivity) house_pow_le_pow_house
      _ ≤ wd := h_wd_eq
      _ ≤ _ := hwa
  · exact le_trans (pow_le_pow_right₀ hm1 (by omega)) hR.s_lower_bound_2

theorem algebraic_bound_main {m A η c s e ℓ : ℝ} (hm : 10 ^ 6 ≤ m) (h_a_pow_bound : m ^ 6 ≤ A) (h_upper_bound_5 : A ≤ 2 * m ^ 6)
    (h_cc_nonzero : 0 ≤ η) (hη : η * m ^ 40 ≤ 1) (hc0 : 0 ≤ c) (hc : c * m ^ 30 = 1) (hs : s ≤ c)
    (he : e ≤ c) (nonneg_l : 0 ≤ ℓ) (hℓ : ℓ ≤ m) :
    (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 ≤ A ^ 2 := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hm0 : 0 ≤ m := by linarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hm1) h_a_pow_bound
  have h_poly_coeff_nonneg : 0 ≤ A := by linarith
  have exp_inv_level_two : 0 ≤ m ^ 4 := by positivity
  have h_size_bound : 6 * m ^ 4 ≤ A := by
    have exponential_inverse_for_level_two : 6 ≤ m ^ 2 := by nlinarith
    calc 6 * m ^ 4 ≤ m ^ 2 * m ^ 4 := by nlinarith
      _ = m ^ 6 := by ring
      _ ≤ A := h_a_pow_bound
  have t1 : 2 * A * m ^ 4 ≤ A ^ 2 / 3 := by nlinarith [mul_le_mul_of_nonneg_left h_size_bound h_poly_coeff_nonneg]
  have h_radical_pos : 12 ≤ m ^ 36 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have h_mem_adjoin_2 : η * m ^ 4 * 12 ≤ 1 := by
    have h1 : η * m ^ 4 * 12 ≤ η * m ^ 4 * m ^ 36 := mul_le_mul_of_nonneg_left h_radical_pos (by positivity)
    have h2 : η * m ^ 4 * m ^ 36 = η * m ^ 40 := by ring
    linarith
  have t2 : 4 * A ^ 2 * η * m ^ 4 ≤ A ^ 2 / 3 := by
    have hA2 : 0 ≤ A ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_mem_adjoin_2 hA2]
  have hsum : A * c + s + e ≤ 3 * (A * c) := by
    have : c ≤ A * c := le_mul_of_one_le_left hc0 hA1
    linarith
  have h_p_adic_exp : ℓ * m ^ 4 ≤ m ^ 5 := by
    calc ℓ * m ^ 4 ≤ m * m ^ 4 := mul_le_mul_of_nonneg_right hℓ exp_inv_level_two
      _ = m ^ 5 := by ring
  have coeff_map_3 : A ^ 3 ≤ 8 * m ^ 18 := by
    calc A ^ 3 ≤ (2 * m ^ 6) ^ 3 := pow_le_pow_left₀ h_poly_coeff_nonneg h_upper_bound_5 3
      _ = 8 * m ^ 18 := by ring
  have h_iterate_bound_8 : 10 ^ 6 ≤ m ^ 7 := le_trans hm (le_self_pow₀ hm1 (by norm_num))
  have preservation : c * m ^ 23 * 10 ^ 6 ≤ 1 := by
    have h1 : c * m ^ 23 * 10 ^ 6 ≤ c * m ^ 23 * m ^ 7 := mul_le_mul_of_nonneg_left h_iterate_bound_8 (by positivity)
    have h2 : c * m ^ 23 * m ^ 7 = c * m ^ 30 := by ring
    linarith
  have v_le_bound_expr : A ^ 3 * c * m ^ 5 ≤ 8 * (c * m ^ 23) := by
    calc A ^ 3 * c * m ^ 5 ≤ 8 * m ^ 18 * c * m ^ 5 := by gcongr
      _ = 8 * (c * m ^ 23) := by ring
  have sum_bounded_by_next_growth : 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 ≤ A ^ 2 / 3 := by
    have homogeneous_ideal_mem : 0 ≤ 10 ^ 4 * (A * A) ^ 2 := by positivity
    have ell_m4_nonneg : 0 ≤ ℓ * m ^ 4 := by positivity
    calc 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4
        = 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * (ℓ * m ^ 4) := by ring
      _ ≤ 10 ^ 4 * (A * A) ^ 2 * (3 * (A * c)) * m ^ 5 := by gcongr
      _ = 3 * 10 ^ 4 * A ^ 2 * (A ^ 3 * c * m ^ 5) := by ring
      _ ≤ 3 * 10 ^ 4 * A ^ 2 * (8 * (c * m ^ 23)) := by gcongr
      _ ≤ A ^ 2 / 3 := by nlinarith [sq_nonneg A]
  have e1 : (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 =
      2 * A * m ^ 4 + 4 * A ^ 2 * η * m ^ 4 + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 := by ring
  rw [e1]
  linarith

theorem energy_bound_under_hR {κ infinite_place_coefficient_data : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (h_second_component_11 : infinite_place_coefficient_data ≤ κ) {U : ℝ} (h_bound_57 : 0 ≤ U)
    (hU : U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η)) :
    0 ≤ (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_coefficient_data ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_coefficient_data) ≤ G := by
  obtain ⟨hm, nonneg_l, h_p_adic_exp, h_n0_lower, h_a_pow_bound, h_upper_bound_5, h_entropy_bound_13, hG, -, -, -, -, -⟩ := consequences_of_relation_hR_part2 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) h_entropy_bound_13
  have valuation_compat_2 : (0 : ℝ) ≤ (200 * ℓ) ^ infinite_place_coefficient_data := by positivity
  have hC : (200 * ℓ) ^ infinite_place_coefficient_data ≤ (m : ℝ) := le_trans (pow_le_pow_right₀ h_n0_lower h_second_component_11) hR.power_bound_3
  have exp_nilpotent_intertiner : Real.exp g.η ≤ 3 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans g.eta_bound_5 (by norm_num))
    have h2 := Real.exp_one_lt_d9
    linarith
  have hU' : U ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
    calc U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := hU
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * 3) := by gcongr
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
          apply mul_le_mul_of_nonneg_left _ h_poly_coeff_nonneg
          nlinarith
  have h_mem_prime_factors : ℓ ≤ (m : ℝ) := by linarith
  have height_bound_9 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ nonneg_l h_mem_prime_factors 2
    nlinarith
  have h_nonneg_m_l : (0 : ℝ) ≤ (m : ℝ) * ℓ ^ 2 := by positivity
  refine ⟨add_nonneg (mul_nonneg h_nonneg_m_l (by linarith)) (mul_nonneg (mul_nonneg h_poly_coeff_nonneg (by linarith)) valuation_compat_2), ?_⟩
  have exp_cancel : ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul h_upper_bound_5 h_upper_bound_5 h_poly_coeff_nonneg (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h_sub_ne_zero : (m : ℝ) ^ 9 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h13 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h_pow_le_4 : (m : ℝ) ^ 15 ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := by
    calc (m : ℝ) ^ 15 = ((m : ℝ) ^ 5) ^ 3 := by ring
      _ ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := pow_le_pow_left₀ (by positivity) h_entropy_bound_13 3
  have opaque_X_property_from_group_data : (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) ≤
      (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) + 2 * ((m : ℝ) ^ 2 * wd)) :=
    mul_le_mul height_bound_9 (by linarith) (by linarith) (by positivity)
  have h_exp_inequality_2 : ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_coefficient_data ≤
      ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  calc ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_coefficient_data)
      ≤ ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) +
          2 * ((m : ℝ) ^ 2 * wd)) + ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ)) := by
        gcongr
    _ = 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * ((2 ^ h : ℕ) : ℝ) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by ring
    _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (4 * (m : ℝ) ^ 12) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (2 * (m : ℝ) ^ 6) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (4 * (m : ℝ) ^ 12) := by gcongr
    _ = 16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) + 4 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 9) +
          16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 13) := by ring
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) := by
        have bilinear_vanishing_main_implication := mul_le_mul_of_nonneg_left h_sub_ne_zero ha0
        have dot_product_expand := mul_le_mul_of_nonneg_left h13 ha0
        linarith
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3) := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have : 0 ≤ ((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3 := by positivity
        nlinarith
    _ ≤ G := hG

theorem technical_bound_t {κ infinite_place_coefficient_data : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (h_second_component_11 : infinite_place_coefficient_data ≤ κ) {t : ℝ}
    (ht : t ≤ 4 * ((m : ℝ) ^ 2 * wd)) :
    ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) +
        ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinite_place_coefficient_data)) + S ^ 31 ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3) := by
  obtain ⟨hm, nonneg_l, h_p_adic_exp, h_n0_lower, h_a_pow_bound, -, h_entropy_bound_13, -, h_pair_7, -, -, -, -⟩ := consequences_of_relation_hR_part2 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) h_entropy_bound_13
  have hA1 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := le_trans (one_le_pow₀ hm1) h_a_pow_bound
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have h_mem_prime_factors : ℓ ≤ (m : ℝ) := by linarith
  have height_bound_9 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ nonneg_l h_mem_prime_factors 2
    nlinarith
  have h3 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have h_one_le_pow_19 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := by
    calc 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by nlinarith
      _ = (m : ℝ) ^ 6 := by ring
  have first_map_eq : (m : ℝ) * ℓ ^ 2 * 2 ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have spectrum_map_comp_3 : (1 : ℝ) ≤ (200 * ℓ) ^ infinite_place_coefficient_data := one_le_pow₀ h_n0_lower
  have hX : (200 * ℓ) ^ infinite_place_coefficient_data * (200 * ℓ) ≤ (200 * ℓ) ^ (κ + 3) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ h_n0_lower (by omega)
  have four_a_sq_bound : 2 + 4 * (200 * ℓ) ^ infinite_place_coefficient_data ≤ 4 * (200 * ℓ) ^ (κ + 3) := by
    have ell_m4_nonneg : (40000 : ℝ) ≤ 200 * ℓ := by linarith [hR.ell_lower_bound_2]
    have := mul_le_mul_of_nonneg_left ell_m4_nonneg (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ infinite_place_coefficient_data)
    linarith
  have exp_cancel : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by nlinarith
  have h_nonneg_product_5 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by positivity
  have t1 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right first_map_eq ha0
    have e : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) =
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * 2 * ((m : ℝ) ^ 2 * wd)) := by ring
    rw [e, mul_assoc (((2 ^ h : ℕ) : ℝ)) (((2 ^ h : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left this h_poly_coeff_nonneg
  have t2 : ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinite_place_coefficient_data)) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ infinite_place_coefficient_data) := by
    have := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ infinite_place_coefficient_data)
    have pow_two_nonneg_2 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left this pow_two_nonneg_2
    nlinarith
  have sum_bounded_by_next_growth : S ^ 31 ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) :=
    le_trans h_pair_7 (le_mul_of_one_le_left ha0 exp_cancel)
  have hfin := mul_le_mul_of_nonneg_left four_a_sq_bound h_nonneg_product_5
  nlinarith

theorem sqrt_bound_main {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) {e₁ : ℝ}
    (he₁ : e₁ ≤ ((m : ℝ) ^ 30)⁻¹) :
    Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η) +
        10 ^ 4 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ^ 2 *
          (((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S + e₁) * ℓ) ≤
      ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by
  obtain ⟨hm, nonneg_l, h_p_adic_exp, -, h_a_pow_bound, h_upper_bound_5, -, -, -, h_cc_nonzero, hη, h_self_pow, hS1⟩ := consequences_of_relation_hR_part2 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [Real.sqrt_mul_self h_poly_coeff_nonneg]
  have r_nonneg : 0 ≤ ((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [← Real.sqrt_sq r_nonneg]
  apply Real.sqrt_le_sqrt
  have h_degree_bound_22 : (0 : ℝ) < (m : ℝ) ^ 30 := by positivity
  have m_pow40_pos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hc : ((m : ℝ) ^ 30)⁻¹ * (m : ℝ) ^ 30 = 1 := inv_mul_cancel₀ h_degree_bound_22.ne'
  have h_mem_adjoin_2 : g.η * (m : ℝ) ^ 40 ≤ 1 := by
    calc g.η * (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 40)⁻¹ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hη m_pow40_pos.le
      _ = 1 := inv_mul_cancel₀ m_pow40_pos.ne'
  have hs : 1 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
    rw [one_div]; exact inv_anti₀ h_degree_bound_22 h_self_pow
  have construction_bound := algebraic_bound_main hm h_a_pow_bound h_upper_bound_5 h_cc_nonzero.le h_mem_adjoin_2 (by positivity) hc hs he₁ nonneg_l
    (by linarith)
  have exp_inv_level_two : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  have hsq : (((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ)) ^ 2 = ((2 ^ h : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    field_simp
  rw [hsq, le_div_iff₀ exp_inv_level_two]
  exact construction_bound

end additive_combinatorics_sieve.smooth_weight_sieve

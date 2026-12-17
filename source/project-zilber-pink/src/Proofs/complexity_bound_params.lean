import Proofs.pair_correlation_complexity

noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
namespace complexity_bound_parameters

def pair_index_with_even_embedding (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def param_b_n_k_linear (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * pair_index_with_even_embedding b k + 2 * b)
def param_b_n_k_exp (b n k : ℕ) : ℕ := (3 ^ (25 + b) * pair_index_with_even_embedding b k ^ (b + 2)) ^ (8 * n ^ 2)
def param_b_n_k_product (b n k : ℕ) : ℕ := 7 * n * param_b_n_k_exp b n k * b * pair_index_with_even_embedding b k ^ 3 * param_b_n_k_linear b n k ^ 2

theorem complexity_bound_nat_formula (b n k : ℕ) :
    complexity_bound_pair_correlation_complexity b n k = 100 * b * n * pair_index_with_even_embedding b k ^ 3 * param_b_n_k_linear b n k * param_b_n_k_product b n k ^ (2 * b) + 100 := rfl

theorem param_b_k_real_coe (b k : ℕ) : (pair_index_with_even_embedding b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold pair_index_with_even_embedding; push_cast; ring

theorem param_b_n_k_linear_real_coe (b n k : ℕ) : (param_b_n_k_linear b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (pair_index_with_even_embedding b k : ℝ) + 2 * b) := by
  unfold param_b_n_k_linear; push_cast; ring

theorem param_b_n_k_exp_real_coe (b n k : ℕ) : (param_b_n_k_exp b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (pair_index_with_even_embedding b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold param_b_n_k_exp; push_cast; ring

theorem param_b_n_k_product_real_coe (b n k : ℕ) : (param_b_n_k_product b n k : ℝ) =
    7 * n * (param_b_n_k_exp b n k : ℝ) * b * (pair_index_with_even_embedding b k : ℝ) ^ 3 * (param_b_n_k_linear b n k : ℝ) ^ 2 := by
  unfold param_b_n_k_product; push_cast; ring

theorem complexity_bound_real_cast (b n k : ℕ) : (complexity_bound_pair_correlation_complexity b n k : ℝ) =
    100 * b * n * (pair_index_with_even_embedding b k : ℝ) ^ 3 * (param_b_n_k_linear b n k : ℝ) * (param_b_n_k_product b n k : ℝ) ^ (2 * b) + 100 := by
  rw [complexity_bound_nat_formula]; push_cast; ring

theorem power_product_rearrangement_complexity_bound_parameters (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem product_power_distributivity (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

theorem product_lower_bound_complexity_bound_parameters (hC : epsilon_bound_property) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (pair_index_with_even_embedding b k : ℝ) * epsilon_bound_pair_correlation_complexity b k := by
  have h_ceil_bound_4 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h_k_le_d : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := param_b_k_real_coe b k
  have h_e_eq_zero : 0 < (pair_index_with_even_embedding b k : ℝ) := by rw [hE]; positivity
  generalize strong_kernel_prop : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have valuation_compat_2 : 0 ≤ C := hc0.trans hc1
  have transition_matrix_existence : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg valuation_compat_2 transition_matrix_existence) transition_matrix_existence]
  have h1 : 100 * ((b:ℝ) + 1) ≤ pair_index_with_even_embedding b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (max_bound_times_six b * k + 1) ≤ pair_index_with_even_embedding b k := by
    rw [hE]
    calc (k:ℝ) * (max_bound_times_six b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (max_bound_times_six b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 transition_matrix_existence])
  have heq : epsilon_bound_pair_correlation_complexity b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (max_bound_times_six b * k + 1))) := rfl
  have exists_orthogonal_nilpotent_element : 1 / (pair_index_with_even_embedding b k : ℝ) ≤ epsilon_bound_pair_correlation_complexity b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ h_e_eq_zero]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ h_e_eq_zero] at exists_orthogonal_nilpotent_element; linarith

theorem sigma_bound_triple_inequality {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (sorted_enumeration_tail : 1 ≤ E * e) :
    20 ≤ sigma_bound b n e ∧ sigma_bound b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (sigma_bound b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have h_ceil_bound_4 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h_inv_e_le_e : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have h_level_bound_2 : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have nonvanishing_log_representation : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have h_log_nonneg_29 : 0 ≤ Real.log (1 / e) := Real.log_nonneg h_level_bound_2
  have h_constants_bound : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have h_log3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : sigma_bound b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have h_exp_eq_abs_norm : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize h_indicator_sum : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA h_exp_eq_abs_norm
  have l_pos : 0 ≤ L := by
    rw [← h_indicator_sum]; exact add_nonneg (mul_nonneg (by positivity) h_log_nonneg_29) (mul_nonneg (by positivity) h_log3_nonneg)
  have h_valuation_comap : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left h_constants_bound (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← h_indicator_sum]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have h_max_lt_chain : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have exponential_inverse_for_level_two : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt l_pos]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : sigma_bound b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left exponential_inverse_for_level_two (by positivity)
    calc Real.exp (sigma_bound b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h_exp_eq_abs_norm _

theorem scaled_product_lower_bound {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (sorted_enumeration_tail : 1 ≤ E * e)
    (h_sigma_lower_bound : 20 ≤ sigma_bound b n e) (sigma_upper_bound : sigma_bound b n e ≤ Ab) (h_intro_var_36 : 1 ≤ H * Real.exp (-(sigma_bound b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * scaled_product_pair_correlation_complexity b n e := by
  have h_ceil_bound_4 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [scaled_product_pair_correlation_complexity, scaled_om, delta_ratio_pair_correlation_complexity]
  generalize g_analytic_at : sigma_bound b n e = A at h_sigma_lower_bound sigma_upper_bound h_intro_var_36 ⊢
  generalize h_sigma_8 : Real.exp (-A ^ 2 / 2) = Z at h_intro_var_36 ⊢
  have h_poly_coeff_nonneg : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have corollary_Q : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have quadratic_form_real_part_nonnegativity : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ h_intro_var_36) (one_le_pow₀ sorted_enumeration_tail)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ h_poly_coeff_nonneg]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := product_power_distributivity _ _ _ _ b

theorem fraction_upper_bound_via_sigma {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (sorted_enumeration_tail : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (h_sigma_lower_bound : 20 ≤ sigma_bound b n e) (sigma_upper_bound : sigma_bound b n e ≤ Ab) (h_intro_var_36 : 1 ≤ H * Real.exp (-(sigma_bound b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (scaled_om b n e * (e * delta_ratio_pair_correlation_complexity b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have h_ceil_bound_4 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [scaled_om, delta_ratio_pair_correlation_complexity]
  generalize g_analytic_at : sigma_bound b n e = A at h_sigma_lower_bound sigma_upper_bound h_intro_var_36 ⊢
  generalize h_sigma_8 : Real.exp (-A ^ 2 / 2) = Z at h_intro_var_36 ⊢
  have h_z_nonneg : 0 < Z := by rw [← h_sigma_8]; exact Real.exp_pos _
  have h_poly_coeff_nonneg : 0 < A := by linarith
  have h_ab_ge_one : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have corollary_Q : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have quadratic_form_real_part_nonnegativity : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    power_product_rearrangement_complexity_bound_parameters _ _ _ _ _ b
  have graded_eigenvector_fixed : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, graded_eigenvector_fixed]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ sorted_enumeration_tail) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ h_intro_var_36) (one_le_pow₀ sorted_enumeration_tail)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ h_poly_coeff_nonneg]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ h_ceil_bound_4)) (one_le_pow₀ hE)) (one_le_pow₀ h_ab_ge_one)
  rw [div_le_iff₀ hD]
  have number_field_height_bound_main : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 number_field_height_bound_main
  linarith

end complexity_bound_parameters

set_option maxHeartbeats 1000000 in
open complexity_bound_parameters in
theorem main_result_5 : epsilon_implies_comparison := by
  intro hC b n k hb hn hk
  have h_ceil_bound_4 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have sorted_enumeration_tail := product_lower_bound_complexity_bound_parameters hC hb hk
  generalize h_eval_factorization : (pair_index_with_even_embedding b k : ℝ) = E at sorted_enumeration_tail
  have h_e_eq_zero : (0:ℝ) ≤ E := by rw [← h_eval_factorization]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg h_e_eq_zero (sub_nonneg.2 he1)]
  obtain ⟨h_sigma_lower_bound, sigma_upper_bound, x_times_h_ne_zero⟩ := sigma_bound_triple_inequality hb hn he0 he1 sorted_enumeration_tail
  have coprime_implies_result := param_b_n_k_linear_real_coe b n k
  have h_continuous_on_2 := param_b_n_k_exp_real_coe b n k
  have h_continuous_ext := param_b_n_k_product_real_coe b n k
  have hF := complexity_bound_real_cast b n k
  rw [h_eval_factorization] at coprime_implies_result h_continuous_on_2 h_continuous_ext hF
  rw [← coprime_implies_result] at sigma_upper_bound
  rw [← h_continuous_on_2] at x_times_h_ne_zero
  generalize (param_b_n_k_linear b n k : ℝ) = Ab at sigma_upper_bound coprime_implies_result h_continuous_ext hF
  generalize (param_b_n_k_exp b n k : ℝ) = H at x_times_h_ne_zero h_continuous_on_2 h_continuous_ext
  generalize (param_b_n_k_product b n k : ℝ) = Y at h_continuous_ext hF
  generalize (complexity_bound_pair_correlation_complexity b n k : ℝ) = F at hF ⊢
  generalize he : epsilon_bound_pair_correlation_complexity b k = e at *
  have h_poly_coeff_nonneg : 0 < sigma_bound b n e := by linarith
  have h_ab_ge_one : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (sigma_bound b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans x_times_h_ne_zero
  have h_intro_var_36 : 1 ≤ H * Real.exp (-(sigma_bound b n e) ^ 2 / 2) := by
    have h0 : Real.exp (sigma_bound b n e ^ 2 / 2) * Real.exp (-(sigma_bound b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show sigma_bound b n e ^ 2 / 2 + -(sigma_bound b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right x_times_h_ne_zero (Real.exp_pos _).le
  have boolean_component_weight := scaled_product_lower_bound hb hn he0 sorted_enumeration_tail h_sigma_lower_bound sigma_upper_bound h_intro_var_36
  have hx := fraction_upper_bound_via_sigma hb hn he0 sorted_enumeration_tail hE hH h_sigma_lower_bound sigma_upper_bound h_intro_var_36
  rw [← h_continuous_ext] at boolean_component_weight hx
  have hY : 1 ≤ Y := by
    rw [h_continuous_ext]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) h_ceil_bound_4)
      (one_le_pow₀ hE)) (one_le_pow₀ h_ab_ge_one)
  have h_kappa_prop : 1 ≤ Y ^ b := one_le_pow₀ hY
  have h_one_le_pow_8 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have number_field_height_bound_main : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le h_ceil_bound_4 hnR
  have implies_euclidean_plane : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have lie_adj_intertwining : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have omega1_relation : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le number_field_height_bound_main lie_adj_intertwining) h_one_le_pow_8)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le number_field_height_bound_main implies_euclidean_plane) h_one_le_pow_8)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le number_field_height_bound_main lie_adj_intertwining) h_ab_ge_one) h_kappa_prop)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le number_field_height_bound_main h_one_le_pow_8)
  have h_matroid_closure_2 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE h_ab_ge_one)
  have h_one_le_ratio : 1 ≤ Ab / sigma_bound b n e := by rw [le_div_iff₀ h_poly_coeff_nonneg]; linarith
  have h_one_le_nu : e / sigma_bound b n e ≤ 1 := by rw [div_le_iff₀ h_poly_coeff_nonneg]; linarith
  have h_nonneg_5 : 0 ≤ e / sigma_bound b n e := by positivity
  have h_e_ratio_le_one : e * (e / sigma_bound b n e) ≤ 1 := (mul_le_of_le_one_left h_nonneg_5 he1).trans h_one_le_nu
  have h_nonneg_prod : 0 ≤ e * (e / sigma_bound b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / sigma_bound b n e) * (E * e) := one_le_mul_of_one_le_of_one_le h_one_le_ratio sorted_enumeration_tail
      _ = Ab * E * (e / sigma_bound b n e) := by ring
      _ ≤ F * (e / sigma_bound b n e) := mul_le_mul_of_nonneg_right (by linarith) h_nonneg_5
  · have cons_le_sum_pairs : 0 ≤ scaled_product_pair_correlation_complexity b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * scaled_product_pair_correlation_complexity b n e :=   boolean_component_weight
      _ = (2 * Y ^ b) * (scaled_product_pair_correlation_complexity b n e /    2) := by ring
      _ ≤ F * (scaled_product_pair_correlation_complexity b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : epsilon_factor b n e = max 3 (8 / (e * (e * (e / sigma_bound b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have z_sub_x_ne_zero := one_le_mul_of_one_le_of_one_le h_one_le_ratio (one_le_pow₀ (n := 3) sorted_enumeration_tail)
      calc (8:ℝ) ≤ 8 * ((Ab / sigma_bound b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / sigma_bound b n e))) := by ring
        _ ≤ F * (e * (e * (e / sigma_bound b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : norm_bound_pair_correlation_complexity b n e = max 2 (|threshold_max_pair_correlation_complexity b n e + e * (e / sigma_bound b n e)| + 2) := rfl
      have hr : threshold_max_pair_correlation_complexity b n e = max (5 * delta_ratio_pair_correlation_complexity b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (scaled_om b n e * (e * delta_ratio_pair_correlation_complexity b n e) ^ b)))) := rfl
      have h_approximation_bound_2 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (scaled_om b n e * (e * delta_ratio_pair_correlation_complexity b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [h_approximation_bound_2]))
          _ = _ := Real.sqrt_sq (by linarith)
      have norm_sq_eq_4 : delta_ratio_pair_correlation_complexity b n e ≤ 1 := by unfold delta_ratio_pair_correlation_complexity; exact h_one_le_nu
      have h_delta_bound_3 : 0 ≤ threshold_max_pair_correlation_complexity b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : threshold_max_pair_correlation_complexity b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg h_delta_bound_3 h_nonneg_prod)]
      linarith

end bounded_height_framework.E.pair_correlation_complexity

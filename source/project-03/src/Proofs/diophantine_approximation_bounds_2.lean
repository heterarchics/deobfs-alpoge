module
public import Proofs.irreducible_poly_eval
public import Proofs.padic_log_decomposition

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

theorem polynomial_evaluation_identity_diophantine_approximation_bounds_3 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    eval_two_var (multivar_poly_from_degree_poly d f) x y = eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y * x * y := by
  simp [multivar_poly_from_degree_poly, eval_two_var]

theorem log_bound_implies_power_bound {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem schwarz_lemma_inequality {d ε a h lx lF lambda_slope linear_poly_t off σ K N : ℝ} (hd : 2 ≤ d) (epsilon_minus_one_mem : ε ≤ 1) (homogeneous_degree : a ≤ h)
    (hxh : lx ≤ h) (hSB : (d + 2 - (2 + 2 / 3 * ε) - 2 * (ε / 12)) * h < off + N * σ)
    (hoff : off ≤ lF + lx + a + linear_poly_t) (hF : lF ≤ d * a + K + lambda_slope) (hK : K + N * σ ≤ ε * a / 6) :
    a * (-2 - ε) < lambda_slope + linear_poly_t := by
  have h5 : 0 ≤ (d - 1 - 5 / 6 * ε) * (h - a) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem admissible_condition_bound (D t : ℕ) : admissible_condition (aux_param_d_t D t) D (2 + 2 / (3 * ((t : ℝ) + 1))) := by
  left
  set T : ℝ := (t : ℝ) + 1 with hT
  have analytic_approx : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have valuation_subring_integral_2 : 0 < T := by linarith
  have h_delta_nonneg_2 : 0 < 2 / (3 * T) := by positivity
  set κ : ℝ := 2 + 2 / (3 * T) with hκ
  have h_softplus_cont_diff : 2 ≤ κ := by linarith
  have h_nonneg_expression : 0 < κ := by linarith
  refine ⟨h_softplus_cont_diff, ?_⟩
  set s : ℝ := 1 / κ with hs
  have hseq : s = 3 * T / (6 * T + 2) := by
    rw [hs, hκ]
    field_simp
    ring
  have hs1 : s ≤ 1 := by rw [hseq, div_le_one (by positivity)]; linarith
  set M : ℝ := 3 * T * (3 * T + 2) with hM
  have omega1_relation : 0 < M := by positivity
  set q : ℝ := 4 * s * (1 - s) with hq
  have zero_character_bounded_denominator : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hqa : q * (1 + 1 / M) = 1 := by
    rw [hq, hseq, hM]
    field_simp
    ring
  have integral_valued_implies_bounded_denominator : q ≤ 1 := by
    have : 0 ≤ q * (1 / M) := mul_nonneg zero_character_bounded_denominator (by positivity)
    nlinarith
  have h_pow_bound_8 : 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) :=
    one_add_mul_le_pow (by have : 0 ≤ 1 / M := by positivity
                           linarith) _
  have h4 : (19 : ℝ) / 15 ≤ 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) := by
    have hc : ((4 * (t + 1) ^ 2 : ℕ) : ℝ) = 4 * T ^ 2 := by
      rw [hT]
      push_cast
      ring
    rw [hc, hM]
    have : (4 : ℝ) / 15 ≤ 4 * T ^ 2 * (1 / (3 * T * (3 * T + 2))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow2 : 2 ≤ (1 + 1 / M) ^ (12 * (t + 1) ^ 2) := by
    have h12 : 12 * (t + 1) ^ 2 = 4 * (t + 1) ^ 2 * 3 := by ring
    rw [h12, pow_mul]
    have u_pow_pos : (19 : ℝ) / 15 ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) := h4.trans h_pow_bound_8
    calc (2 : ℝ) ≤ (19 / 15) ^ 3 := by norm_num
      _ ≤ ((1 + 1 / M) ^ (4 * (t + 1) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) u_pow_pos 3
  have hqm : q ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 := by
    have house_one_le_one_house_function_and_theta_polynomials : q ^ (12 * (t + 1) ^ 2) * (1 + 1 / M) ^ (12 * (t + 1) ^ 2) = 1 := by
      rw [← mul_pow, hqa, one_pow]
    have h_pow_nonneg_6 : 0 ≤ q ^ (12 * (t + 1) ^ 2) := pow_nonneg zero_character_bounded_denominator _
    nlinarith
  have hdk : (D : ℝ) < 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D
  have hn : aux_param_d_t D t = 12 * (t + 1) ^ 2 * (Nat.log 2 D + 1) + 2 := by
    unfold aux_param_d_t
    ring
  have hpn : q ^ aux_param_d_t D t ≤ (1 / 2) ^ (Nat.log 2 D + 1) :=
    calc q ^ aux_param_d_t D t ≤ q ^ (12 * (t + 1) ^ 2 * (Nat.log 2 D + 1)) :=
          pow_le_pow_of_le_one zero_character_bounded_denominator integral_valued_implies_bounded_denominator (by omega)
      _ = (q ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 D + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 D + 1) := pow_le_pow_left₀ (pow_nonneg zero_character_bounded_denominator _) hqm _
  have h_bound_26 : (D : ℝ) * q ^ aux_param_d_t D t ≤ 1 :=
    calc (D : ℝ) * q ^ aux_param_d_t D t ≤ D * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg D)
      _ ≤ 2 ^ (Nat.log 2 D + 1) * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  have h_kappa_exists_2 : 4 * (κ - 1) = q * κ ^ 2 := by
    rw [hq, hs]
    field_simp
  calc (D : ℝ) * (4 * (κ - 1)) ^ aux_param_d_t D t = (D * q ^ aux_param_d_t D t) * κ ^ (2 * aux_param_d_t D t) := by
        rw [h_kappa_exists_2, mul_pow, ← pow_mul]; ring
    _ ≤ 1 * κ ^ (2 * aux_param_d_t D t) := mul_le_mul_of_nonneg_right h_bound_26 (by positivity)
    _ = κ ^ (2 * aux_param_d_t D t) := one_mul _

theorem main_result_under_hypotheses_diophantine_approximation_bounds_3 (hF : irreducible_poly_conjecture) (hP : padic_norm_product_inequality) : specific_admissibility_coverage := by
  intro C hC d t hd f hfd hirr α hα S hS x y hx hy hxy h_height_error_eq
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hX : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have moller_character_formula : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hF0 : eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y ≠ 0 := homogenize_nonvanishing hfd hd hirr x y hy.ne'
  obtain ⟨hG, hLc⟩ := hF d f hfd hd hirr
  have complexification_tensor_lift : 1 ≤ complexification_and_tensor_lift f := by
    rw [← homogenize_natDegree d f]
    apply nonzero_poly_lower_bound
    intro h
    apply hF0
    rw [h]
    simp [eval_two_var]
  have h_pow_pos_5 : 0 < complexification_and_tensor_lift f := by linarith
  have h_log_discr : 0 ≤ Real.log (complexification_and_tensor_lift f) := Real.log_nonneg complexification_tensor_lift
  have hσ : 0 ≤ sum_logs_of_set S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have h_log_two_nonneg : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have epsilon_minus_one_mem : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have epsilon_tendsto_zero : ε * ((t : ℝ) + 1) = 1 := by rw [hε]; field_simp
  have hκ : (2 : ℝ) / (3 * ((t : ℝ) + 1)) = 2 / 3 * ε := by rw [hε]; field_simp
  have hβ : 1 / (((aux_param_t t : ℕ) : ℝ) + 1) = ε / 12 := by
    rw [hε, show ((aux_param_t t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold aux_param_t; push_cast; ring]
    field_simp
  have hc0 : (0 : ℝ) ≤ (C (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) : ℝ) := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ (aux_param_d_t (d + 2) t : ℝ) := Nat.cast_nonneg _
  have hT : (auxiliary_expression_c C d t : ℝ) = ((d : ℝ) + 6) * ((C (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) : ℝ) +
      8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (aux_param_d_t (d + 2) t : ℝ) := by
    unfold auxiliary_expression_c; push_cast; ring
  have h_q_plus_one_bound : 1 + Real.log (complexification_and_tensor_lift f) ≤ 1 + Real.log (complexification_and_tensor_lift f) + sum_logs_of_set S := by linarith
  have h_case : (C (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) : ℝ) ≤ (auxiliary_expression_c C d t : ℝ) := by
    have : 0 ≤ ((d : ℝ) + 6) * (8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (aux_param_d_t (d + 2) t : ℝ) := by
      positivity
    rw [hT]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hc0]
  have h_pos_product_3 : (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (aux_param_d_t (d + 2) t : ℝ)) *
      (1 + Real.log (complexification_and_tensor_lift f) + sum_logs_of_set S) ≤ ε * Real.log y := by
    have h1 : 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (aux_param_d_t (d + 2) t : ℝ) ≤ ε * (auxiliary_expression_c C d t : ℝ) := by
      rw [hT]
      have e : ε * (((d : ℝ) + 6) * ((C (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) : ℝ) + 8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) +
          6 * ((t : ℝ) + 1) * (aux_param_d_t (d + 2) t : ℝ)) = ((d : ℝ) + 6) * (C (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) : ℝ) * ε +
          (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (aux_param_d_t (d + 2) t : ℝ)) * (ε * ((t : ℝ) + 1)) := by ring
      rw [e, epsilon_tendsto_zero]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 6) hc0) hε0.le
      linarith
    calc _ ≤ ε * (auxiliary_expression_c C d t : ℝ) * (1 + Real.log (complexification_and_tensor_lift f) + sum_logs_of_set S) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε * ((auxiliary_expression_c C d t : ℝ) * (1 + Real.log (complexification_and_tensor_lift f) + sum_logs_of_set S)) := by ring
      _ ≤ ε * Real.log y := mul_le_mul_of_nonneg_left h_height_error_eq hε0.le
  have log_sum_lt_eps_log_y : Real.log 2 + Real.log (complexification_and_tensor_lift f) < ε * Real.log y := by
    have hW : (1 : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (aux_param_d_t (d + 2) t : ℝ) := by nlinarith
    have := mul_le_mul hW h_q_plus_one_bound (by linarith) (by linarith)
    nlinarith
  obtain ⟨hoff, eval_homogenized⟩ := hP S hS (eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y) x y hF0 hx hy.ne'
  have hq_inv : 0 < ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) :=
    lt_of_lt_of_le (by positivity) eval_homogenized
  have log_witness_bound : -(Real.log |(x : ℝ)| + Real.log y) ≤
      Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
    have := Real.log_le_log (by positivity) eval_homogenized
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hX.ne' (abs_pos.mpr hY.ne').ne',
      abs_of_pos hY] at this
    linarith
  have h_eval_zero_11 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have top_val_lt_top : |α| ≤ complexification_and_tensor_lift f := root_bound_by_leading_coeff hfd (by omega) rational_in_zmultiples_implies_zero complexification_tensor_lift h_eval_zero_11
  have boolean_component_weight := homogenize_eval_dehomogenization (K := ℝ) hfd.le x y hY.ne'
  have h_poly_coeff_nonneg : 0 < |α - x / y| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hF0 ?_)
    have : ((eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ) = 0 := by rw [boolean_component_weight, ← heq, h_eval_zero_11, mul_zero]
    exact_mod_cast this
  apply log_bound_implies_power_bound hY (mul_pos h_poly_coeff_nonneg hq_inv)
  rw [Real.log_mul h_poly_coeff_nonneg.ne' hq_inv.ne']
  by_cases h1 : |α - x / y| ≤ 1
  ·
    have homogeneous_degree : Real.log y ≤ Real.log (max_abs_int_pair x y) :=
      Real.log_le_log hY (le_max_of_le_right (le_abs_self _))
    have hxh : Real.log |(x : ℝ)| ≤ Real.log (max_abs_int_pair x y) := Real.log_le_log hX (le_max_left _ _)
    have h_coefficient_bound : (C (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) : ℝ) * (1 + Real.log (continuity_law_structure (multivar_poly_from_degree_poly d f))) ≤
        Real.log (max_abs_int_pair x y) := by
      rw [hLc]
      calc _ ≤ (auxiliary_expression_c C d t : ℝ) * (1 + Real.log (complexification_and_tensor_lift f) + sum_logs_of_set S) :=
            mul_le_mul h_case h_q_plus_one_bound (by linarith) (by linarith)
        _ ≤ Real.log y := h_height_error_eq
        _ ≤ _ := homogeneous_degree
    have gz_nonzero : eval_two_var (multivar_poly_from_degree_poly d f) x y ≠ 0 := by
      rw [polynomial_evaluation_identity_diophantine_approximation_bounds_3]; exact mul_ne_zero (mul_ne_zero hF0 hx) hy.ne'
    have h2n : 2 ≤ aux_param_d_t (d + 2) t := Nat.le_add_left 2 _
    have h_compact_covering : admissible_condition (aux_param_d_t (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) := admissible_condition_bound (d + 2) t
    have diophantine_bound_2 : diophantine_bound_with_sieve (aux_param_d_t (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) (1 / (((aux_param_t t : ℕ) : ℝ) + 1))
        (C (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t)) (multivar_poly_from_degree_poly d f) :=
      hC (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) h2n (by omega) _ h_compact_covering _ hG
    have hSB := diophantine_bound_2 S hS x y hxy gz_nonzero h_coefficient_bound
    rw [polynomial_evaluation_identity_diophantine_approximation_bounds_3, hκ, hβ] at hSB
    push_cast at hSB
    have hrR : |(x : ℝ) / y| ≤ complexification_and_tensor_lift f + 1 := by
      have h := abs_add_le α ((x : ℝ) / y - α)
      rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
      linarith
    have hlip := poly_eval_lipschitz_bound hfd (by linarith : (1 : ℝ) ≤ complexification_and_tensor_lift f + 1) hrR (by linarith : |α| ≤ complexification_and_tensor_lift f + 1)
    rw [h_eval_zero_11, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
    have moller_remainder : |((eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| ≤
        (y : ℝ) ^ d * ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * |α - x / y|) := by
      rw [boolean_component_weight, abs_mul, abs_pow, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le d)
    have finrank_pos_6 : (0 : ℝ) < d := by linarith
    have p1 : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hY d
    have p2 : (0 : ℝ) < (d : ℝ) * complexification_and_tensor_lift f := mul_pos finrank_pos_6 h_pow_pos_5
    have two_pow_le_ack_three : (0 : ℝ) < (complexification_and_tensor_lift f + 1) ^ d := pow_pos (by linarith) d
    have h_log_f : Real.log |((eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| ≤ (d : ℝ) * Real.log y +
        (Real.log d + Real.log (complexification_and_tensor_lift f) + (d : ℝ) * Real.log (complexification_and_tensor_lift f + 1)) + Real.log |α - x / y| := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hF0)) moller_remainder
      rw [Real.log_mul p1.ne' (mul_pos (mul_pos p2 two_pow_le_ack_three) h_poly_coeff_nonneg).ne', Real.log_mul (mul_pos p2 two_pow_le_ack_three).ne' h_poly_coeff_nonneg.ne',
        Real.log_mul p2.ne' two_pow_le_ack_three.ne', Real.log_mul finrank_pos_6.ne' h_pow_pos_5.ne', Real.log_pow, Real.log_pow] at this
      linarith
    have hN : (((aux_param_d_t (d + 2) t - 1 : ℕ) : ℕ) : ℝ) ≤ (aux_param_d_t (d + 2) t : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have log_approx_bound : Real.log d + Real.log (complexification_and_tensor_lift f) + (d : ℝ) * Real.log (complexification_and_tensor_lift f + 1) +
        (((aux_param_d_t (d + 2) t - 1 : ℕ) : ℕ) : ℝ) * sum_logs_of_set S ≤ ε * Real.log y / 6 := by
      have e1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos finrank_pos_6
      have e2 : Real.log (complexification_and_tensor_lift f + 1) ≤ 1 + Real.log (complexification_and_tensor_lift f) := by
        have := Real.log_le_log (by linarith) (show complexification_and_tensor_lift f + 1 ≤ 2 * complexification_and_tensor_lift f by linarith)
        rw [Real.log_mul two_ne_zero h_pow_pos_5.ne'] at this
        linarith
      have eval_rename_sum_inr_eq_aeval_map : (d : ℝ) * Real.log (complexification_and_tensor_lift f + 1) ≤ d * (1 + Real.log (complexification_and_tensor_lift f)) :=
        mul_le_mul_of_nonneg_left e2 finrank_pos_6.le
      have bounded_rational_projection_from_linear_map : 12 * (d : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) := by
        linarith [sq_nonneg (d : ℝ), finrank_pos_6]
      have bounded_height_and_index_main_implication : 0 ≤ (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) - 6 * ((d : ℝ) + 1)) * Real.log (complexification_and_tensor_lift f) :=
        mul_nonneg (by linarith [sq_nonneg (d : ℝ), finrank_pos_6]) h_log_discr
      have nonzero_weight_existence_main_implication_chains_2 : 0 ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) * sum_logs_of_set S := by positivity
      have h_weight_3 : 0 ≤ (aux_param_d_t (d + 2) t : ℝ) * Real.log (complexification_and_tensor_lift f) := mul_nonneg quadratic_form_real_part_nonnegativity h_log_discr
      have opaque_ten_hypothesis_implication_chain := mul_le_mul_of_nonneg_right hN hσ
      linarith
    rw [abs_of_pos hY] at hoff
    exact schwarz_lemma_inequality moller_character_formula epsilon_minus_one_mem homogeneous_degree hxh hSB hoff h_log_f log_approx_bound
  ·
    push_neg at h1
    have inverse_in_a_prime : 0 < Real.log |α - x / y| := Real.log_pos h1
    have h_integrable_4 : -(Real.log 2 + Real.log (complexification_and_tensor_lift f)) - 2 * Real.log y ≤
        Real.log |α - x / y| + Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      by_cases h2 : |(x : ℝ)| ≤ 2 * complexification_and_tensor_lift f * y
      · have := Real.log_le_log hX h2
        rw [Real.log_mul (by positivity) hY.ne', Real.log_mul two_ne_zero h_pow_pos_5.ne'] at this
        linarith
      · push_neg at h2
        have habs : |(x : ℝ) / y| - |α| ≤ |α - x / y| := by
          rw [abs_sub_comm α]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_div, abs_of_pos hY] at habs
        have hL2 : complexification_and_tensor_lift f ≤ |(x : ℝ)| / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : |(x : ℝ)| / y - |(x : ℝ)| / (2 * y) = |(x : ℝ)| / (2 * y) := by field_simp; ring
        have independent_on_Z : |(x : ℝ)| / (2 * y) ≤ |α - x / y| := by linarith
        have := Real.log_le_log (by positivity) independent_on_Z
        rw [Real.log_div hX.ne' (by positivity), Real.log_mul two_ne_zero hY.ne'] at this
        linarith
    linarith


theorem unconditional_specific_admissibility_coverage : specific_admissibility_coverage := main_result_under_hypotheses_diophantine_approximation_bounds_3 irreducible_poly_conjecture_instance restated_result

end bounded_height_framework.diophantine_approximation_bounds_2

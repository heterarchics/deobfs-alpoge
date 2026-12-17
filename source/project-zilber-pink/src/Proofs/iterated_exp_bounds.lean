import Mathlib
import Proofs.hecke_degree_bound
import Proofs.bounded_height_finiteness
import Proofs.iterated_exponential_bounds
import Proofs.bounded_degree_approximation
import Proofs.schining_analytic_continuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.iterated_exponential_bounds

noncomputable section

theorem two_pow_le_V_pow {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem one_le_V_of_two_le {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem polynomial_exponential_bound_iterated_exponential_bounds {V A c : ℝ} (hV : 2 ≤ V) (mem_v_all : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := one_le_V_of_two_le hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (two_pow_le_V_pow hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with h_divides_2
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have hd_one_one : (2048 : ℝ) ≤ V ^ 11 := by
    have := two_pow_le_V_pow hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [h_divides_2, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul mem_v_all hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have cancellation_mod_three : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have existence_bound_nat_param : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right hd_one_one (by positivity)
  nlinarith

theorem iterate_bound_at_six {V A : ℝ} (hV : 2 ≤ V) (mem_v_all : A ≤ V) (B : ℕ) :
    abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow
  exact polynomial_exponential_bound_iterated_exponential_bounds hV mem_v_all (by norm_num) 6 B (by norm_num)

theorem iterate_bound_at_seventy_two {V A : ℝ} (hV : 2 ≤ V) (mem_v_all : A ≤ V) (B : ℕ) :
    abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow
  exact polynomial_exponential_bound_iterated_exponential_bounds hV mem_v_all (by norm_num) 9 B (by norm_num)

theorem iterate_lower_bound_iterated_exponential_bounds {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B m := by
  unfold abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem iterate_composed_bound {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (mem_v_all : A ≤ V) (B : ℕ) :
    abc_analytic_foundation.G.torsion_dimension_growth_bound.main_result_step_two A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (elliptic_torsion_conjecture.matrix_right_inverse + 2))) := by
  have hV1 := one_le_V_of_two_le hV
  unfold abc_analytic_foundation.G.torsion_dimension_growth_bound.main_result_step_two
  have hk := iterate_bound_at_six hV mem_v_all B
  have transition_matrix_existence : 0 ≤ abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 6 := by linarith [iterate_lower_bound_iterated_exponential_bounds hA1 B 6]
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ V ^ 3 := by
    have := two_pow_le_V_pow hV 3
    norm_num at this
    linarith
  have hc : elliptic_torsion_conjecture.ten_to_1800 ^ 2 ≤ V ^ 14400 := by
    unfold elliptic_torsion_conjecture.ten_to_1800
    have eval_sum_result : (10 : ℝ) ≤ V ^ 4 := by
      have := two_pow_le_V_pow hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) eval_sum_result _
      _ = V ^ 14400 := by rw [← pow_mul]
  have v_pow_nine_bound : (360 : ℝ) ≤ V ^ 9 := by
    have := two_pow_le_V_pow hV 9
    norm_num at this
    linarith
  have hkp : abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 6 ^ (elliptic_torsion_conjecture.matrix_right_inverse + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (elliptic_torsion_conjecture.matrix_right_inverse + 2)) := by
    calc abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 6 ^ (elliptic_torsion_conjecture.matrix_right_inverse + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (elliptic_torsion_conjecture.matrix_right_inverse + 2) :=
          pow_le_pow_left₀ transition_matrix_existence hk _
      _ = _ := by rw [← pow_mul]
  have opaque_X_property_from_group_data : 360 * abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 6 ^ (elliptic_torsion_conjecture.matrix_right_inverse + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (elliptic_torsion_conjecture.matrix_right_inverse + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (elliptic_torsion_conjecture.matrix_right_inverse + 2))]
    exact mul_le_mul v_pow_nine_bound hkp (pow_nonneg transition_matrix_existence _) (pow_nonneg (by linarith) _)
  have torsion_pow_bound : (360 * abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 6 ^ (elliptic_torsion_conjecture.matrix_right_inverse + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (elliptic_torsion_conjecture.matrix_right_inverse + 2))) := by
    calc (360 * abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 6 ^ (elliptic_torsion_conjecture.matrix_right_inverse + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (elliptic_torsion_conjecture.matrix_right_inverse + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg transition_matrix_existence _)) opaque_X_property_from_group_data _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (elliptic_torsion_conjecture.matrix_right_inverse + 2))), pow_add V 3 14400]
  have h_sq_nonneg : 0 ≤ elliptic_torsion_conjecture.ten_to_1800 ^ 2 := sq_nonneg _
  have t1 : 6 * elliptic_torsion_conjecture.ten_to_1800 ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul reduction_coordinate_height_dichotomy hc h_sq_nonneg (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 torsion_pow_bound (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg transition_matrix_existence _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem bound_on_counting_function {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (mem_v_all : A ≤ V) (B : ℕ) :
    abc_analytic_foundation.G.torsion_dimension_growth_bound.embed_inr_to_complex A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * elliptic_torsion_conjecture.matrix_right_inverse)) := by
  have hV1 := one_le_V_of_two_le hV
  unfold abc_analytic_foundation.G.torsion_dimension_growth_bound.embed_inr_to_complex
  have hk := iterate_bound_at_seventy_two hV mem_v_all B
  have from_membership := iterate_lower_bound_iterated_exponential_bounds hA1 B 72
  have hkp : abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 72 ^ elliptic_torsion_conjecture.matrix_right_inverse ≤ V ^ ((12 + 9 * (B + 4)) * elliptic_torsion_conjecture.matrix_right_inverse) := by
    calc abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 72 ^ elliptic_torsion_conjecture.matrix_right_inverse ≤ (V ^ (12 + 9 * (B + 4))) ^ elliptic_torsion_conjecture.matrix_right_inverse :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have h_one_le_pow_13 : 1 ≤ abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 72 ^ elliptic_torsion_conjecture.matrix_right_inverse := one_le_pow₀ from_membership
  have eval_sum_result : (1024 : ℝ) ≤ V ^ 10 := by
    have := two_pow_le_V_pow hV 10
    norm_num at this
    linarith
  have opaque_X_property_from_group_data : 576 * abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 72 ^ elliptic_torsion_conjecture.matrix_right_inverse + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * elliptic_torsion_conjecture.matrix_right_inverse) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * elliptic_torsion_conjecture.matrix_right_inverse)]
    have : 576 * abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 72 ^ elliptic_torsion_conjecture.matrix_right_inverse + 15 ≤
        1024 * abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 72 ^ elliptic_torsion_conjecture.matrix_right_inverse := by linarith
    refine this.trans ?_
    exact mul_le_mul eval_sum_result hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * abc_analytic_foundation.G.torsion_dimension_growth_bound.ceil_t_pow A B 72 ^ elliptic_torsion_conjecture.matrix_right_inverse + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * elliptic_torsion_conjecture.matrix_right_inverse)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) opaque_X_property_from_group_data _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem linear_bound_inequality_iterated_exponential_bounds (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (elliptic_torsion_conjecture.matrix_right_inverse + 2)) +
      2 * abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function B ≤ bounded_height_finiteness.entropy_bound_function B := by
  unfold abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function bounded_height_finiteness.entropy_bound_function elliptic_torsion_conjecture.matrix_right_inverse
  norm_num
  nlinarith

theorem degree_plus_counting_bound (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * elliptic_torsion_conjecture.matrix_right_inverse) + abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function B ≤ bounded_height_finiteness.entropy_bound_function B := by
  unfold abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function bounded_height_finiteness.entropy_bound_function elliptic_torsion_conjecture.matrix_right_inverse
  norm_num
  nlinarith

theorem counting_bound_power {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    abc_analytic_foundation.G.span_of_bilinear_pair A B d ≤ (2 * A * m) ^ bounded_height_finiteness.entropy_bound_function B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have h_m_le_n_2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with deriv_norm_bound
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_V_of_two_le hV
  have mem_v_all : A ≤ V := by nlinarith
  have h_support_subset_4 : (m : ℝ) ≤ V := by nlinarith
  have h1 := abc_analytic_foundation.G.torsion_dimension_growth_bound.bound_by_torsion_dimension_growth_bound_2 A (by linarith) B d hd
  have h2 := iterate_composed_bound hV hA1 mem_v_all B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function B ≤ V ^ (2 * abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function B) := by
    calc (d : ℝ) ^ abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function B ≤ (V ^ 2) ^ abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (linear_bound_inequality_iterated_exponential_bounds B)

theorem counting_bound_linear_dim {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    abc_analytic_foundation.G.span_of_pair A B d 15 ≤ (2 * A * m) ^ bounded_height_finiteness.entropy_bound_function B := by
  have h_m_le_n_2 : (1 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  set V : ℝ := 2 * A * m with deriv_norm_bound
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_V_of_two_le hV
  have mem_v_all : A ≤ V := by nlinarith
  have h_support_subset_4 : (m : ℝ) ≤ V := by nlinarith
  have h1 := abc_analytic_foundation.G.torsion_dimension_growth_bound.bound_by_torsion_dimension_growth_bound_3 A (by linarith) B d hd 15 (by norm_num)
  have h2 := bound_on_counting_function hV hA1 mem_v_all B
  have hdr : (d : ℝ) ≤ V := le_trans (by exact_mod_cast hdm) h_support_subset_4
  have h3 : (d : ℝ) ^ abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function B ≤ V ^ abc_analytic_foundation.G.torsion_dimension_growth_bound.entropy_bound_function B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (degree_plus_counting_bound B)

end

end bounded_height_finiteness.iterated_exponential_bounds

namespace bounded_height_finiteness.iterated_exponential_bounds

open abc_analytic_foundation

noncomputable section

theorem discriminant_bound_iterated_exponential_bounds (hW : bounded_height_finiteness.vanishing_propagation) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B)
    (ackermann_13 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ ackermann_13) (h_intro_56 : ℂ) (b c : ℤ) (g_nonzero_tau : h_intro_56 ∈ bounded_coefficient_condition_bounded_growth_radical)
    (hq : h_intro_56 ^ 2 + (b : ℂ) * h_intro_56 + (c : ℂ) = 0) (hj0 : upper_half_part h_intro_56 ∈ ackermann_13)
    (hsq : ∃ r ∈ ackermann_13, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
      (8 * (6 * (Module.finrank ℚ ackermann_13 : ℝ)) *
        (elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse + 15) ^ 4 := by
  obtain ⟨r, h_r_in_domain, norm_inv_two_real_le_one⟩ := hsq
  have moller_character_formula : 1 ≤ Module.finrank ℚ ackermann_13 := Module.finrank_pos
  have h_one_le_k_2 : (1 : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) by
      have := elliptic_torsion_conjecture.explicit_bound_at_least_1024 hA B (show 1 ≤ 6 * Module.finrank ℚ ackermann_13 by omega); omega))
  set K' : ℝ := (elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse with hK'
  set d0 : ℝ := (Module.finrank ℚ ackermann_13 : ℝ) with one_le_d
  have h_one_le_d0 : (1 : ℝ) ≤ d0 := by rw [one_le_d]; exact_mod_cast moller_character_formula
  set Z : ℝ := 8 * (6 * d0) * K' + 15 with one_point_weighted_sum_probabilistic_independence_bounds
  have hZC : (15 : ℝ) ≤ Z := by nlinarith
  have hy : 0 < h_intro_56.im := g_nonzero_tau
  have h_x_eq_four_y_sq : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * h_intro_56.im ^ 2 := by
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hq
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    have hb : (b : ℝ) = -2 * h_intro_56.re := by
      have e : ((b : ℝ) + 2 * h_intro_56.re) * h_intro_56.im = 0 := by linear_combination hasFDeriv_im_of_hasDerivAt
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * h_intro_56.im ^ 2 := by
      push_cast
      rw [hb] at hasFDeriv_re_of_hasDerivAt ⊢
      linear_combination (-4) * hasFDeriv_re_of_hasDerivAt
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : (2 : ℝ) ≤ h_intro_56.im
  · have nonvanishing_log_representation := hW.1 h_intro_56 hY
    obtain ⟨d1, N, moller_column_decomposition, hN1, hNX, h_exp_decay_bound, p_j_eq_two_false⟩ :=
      abc_analytic_foundation.G.elliptic_curve_lattice_period.diophantine_log_bound A B hA hU ackermann_13 hF0 h_intro_56 b c g_nonzero_tau hq hj0 r h_r_in_domain norm_inv_two_real_le_one
    have h_n_le_x : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have h_one_le_n : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans h_one_le_n h_n_le_x
    have k_subset_k' : (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast abc_analytic_foundation.G.elliptic_curve_lattice_period.binomial_product_monotone_in_upper_index (by linarith) B moller_column_decomposition) _
    have hK0 : (0 : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse := pow_nonneg (Nat.cast_nonneg _) _
    rcases p_j_eq_two_false with hc1 | norm_inv_two_complex_le_one
    · have h1 : (N : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse := by exact_mod_cast hc1
      have x_upper_bound : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast              h_exp_decay_bound
      have jac_det_field : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ jac_det_field (by norm_num)
    · have log_bound_8 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := abc_analytic_foundation.G.group_property_g X hX1
      have h_nonneg_product_16 : 0 ≤ (d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse := mul_nonneg (Nat.cast_nonneg _) hK0
      have iterated_deriv_eq : (d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [one_le_d]; exact_mod_cast moller_column_decomposition) k_subset_k' hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse * Real.log (6 * N)) ≤
          (d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans log_bound_8 hq4) h_nonneg_product_16
      have imaginary_part_lower : 2 * Real.pi * h_intro_56.im - 10 ≤
          8 * ((d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans nonvanishing_log_representation norm_inv_two_complex_le_one) h2
        linarith
      have h_poly_cond : 8 * ((d1 : ℝ) * (elliptic_torsion_conjecture.power_bound_property A B d1 : ℝ) ^ elliptic_torsion_conjecture.matrix_right_inverse) + 15 ≤ Z := by
        rw [one_point_weighted_sum_probabilistic_independence_bounds]
        linarith
      exact abc_analytic_foundation.G.elliptic_curve_lattice_period.real_inequality_bound X h_intro_56.im 10 _ Z 15 hy h_x_eq_four_y_sq hX1 h_nonneg_product_16 h_poly_cond (by norm_num)
        (by norm_num) imaginary_part_lower
  · push Not at hY
    have h1 : X ≤ (15 : ℝ) ^ 4 := by
      rw [h_x_eq_four_y_sq]
      nlinarith
    calc X ≤ (15 : ℝ) ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZC 4

theorem approximation_existence_iterated_exponential_bounds (hW : bounded_height_finiteness.vanishing_propagation) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B)
    (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (x : ℂ) (hx : x ∈ F) (preservation : j_invariant_of_algebraic_tau x) :
    bounded_height_finiteness.bounded_quadratic_algebraic_number (abc_analytic_foundation.G.span_of_pair A B (Module.finrank ℚ F) 15) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ abc_analytic_foundation.G.span_of_pair A B (Module.finrank ℚ F) 15 ∧ j_related_by_hecke N x x := by
  obtain ⟨τ, a0, index_three, c0, ha0, zero_character_bounded_denominator, rfl⟩ := preservation
  obtain ⟨a, b, c, ha, hp, hq⟩ := abc_analytic_foundation.G.elliptic_curve_lattice_period.primitive_quadratic_integer_coefficients (τ : ℂ) a0 index_three c0 ha0 zero_character_bounded_denominator
  have hτ : (τ : ℂ) ∈ bounded_coefficient_condition_bounded_growth_radical := τ.im_pos
  have h_remaining_4 : upper_half_part (τ : ℂ) ∈ F := by rw [j_invariant_coeq]; exact hx
  obtain ⟨F', h_witness_57, h_coeff_degree_2, total_coeff_degree, hj, r, h_linear_comb_def, norm_inv_two_real_le_one⟩ :=
    abc_analytic_foundation.G.quadratic_period_field_extension_alt_namespace F hF τ a b c hτ ha hp hq h_remaining_4
  have a_tau_in_set : (a : ℂ) * τ ∈ bounded_coefficient_condition_bounded_growth_radical := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, h_linear_comb_def, by rw [norm_inv_two_real_le_one, hD]⟩
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := discriminant_bound_iterated_exponential_bounds hW A B hA hU F' h_coeff_degree_2 ((a : ℂ) * τ) b (a * c) a_tau_in_set hq' hj hsq
  rw [hD] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hbd' : ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ abc_analytic_foundation.G.span_of_pair A B (Module.finrank ℚ F) 15 :=
    le_trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure (abc_analytic_foundation.G.elliptic_curve_lattice_period.polynomial_bound_via_torsion_and_matrix_log_ratio (by linarith) B total_coeff_degree (by norm_num))
  refine ⟨⟨τ, a, b, c, ha.ne', hq, rfl, hbd'⟩, ?_⟩
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := abc_analytic_foundation.J.j_extended_combined_conditions_holds.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := abc_analytic_foundation.J.j_extended_combined_conditions_holds.2.1.1 (abc_analytic_foundation.J.quadratic_root_matrix a b c κ) τ τ hτ hM
  rw [abc_analytic_foundation.J.sl2z_matrix_mobius_j_invariant.unit_determinant_one hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [j_invariant_coeq] at hrel
  set g := (abc_analytic_foundation.J.quadratic_root_matrix a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have h_g_le_n : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [h_g_le_n]
  have log_ratio_bound_snd : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans log_ratio_bound_snd hbd'

end

end bounded_height_finiteness.iterated_exponential_bounds

namespace bounded_height_finiteness.iterated_exponential_bounds

noncomputable section

theorem monotone_property_in_bound {X Y : ℝ} {x : ℂ} (h : bounded_height_finiteness.bounded_quadratic_algebraic_number X x) (hXY : X ≤ Y) : bounded_height_finiteness.bounded_quadratic_algebraic_number Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

open Polynomial IntermediateField abc_analytic_foundation abc_analytic_foundation.C in
theorem algebraic_independent_approximation_bound (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B) (r : ℕ) (t : Fin r → ℂ)
    (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x y : ℂ) (N : ℕ) (hxa : IsAlgebraic (equivariance_data t) x)
    (hya : IsAlgebraic (equivariance_data t) y) (hdx : (minpoly (equivariance_data t) x).natDegree ≤ m)
    (hdy : (minpoly (equivariance_data t) y).natDegree ≤ m) (h_not_j_invariant_2 : ¬ j_invariant_of_algebraic_tau x) (infimum_related_value : j_related_by_hecke N x y) :
    (N : ℝ) ≤ (2 * A * m) ^ bounded_height_finiteness.entropy_bound_function B := by
  classical
  have b_le_approximation : poly_bounded_at := bounded_height_exponent_implies_compatible_ring_hom abc_analytic_foundation.G.bounded_height_exponent_conjecture_holds
  have valuation_bound_4 : ring_hom_commutes := C_holds
  have nonarch_absval_prop : m_def_11 := namespace_C_main_result_statement
  have h_min_spec : germ_at_zero := g_at_zero_equals_zero_from_conjunction_dup
  have h_refinement_split : abc_analytic_foundation.G.refinement_with_imaginary_split := abc_analytic_foundation.G.bounded_separating_polynomial_bound
  have h_lattice_pair_exists : abc_analytic_foundation.J.j_condition_lattice_pair_exists := abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates
  have hfin := b_le_approximation A B hA hU m
  let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
  have hbx : aeval x b ≠ 0 := by
    simp only [b, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro c' hc' h0
    rw [Set.Finite.mem_toFinset] at hc'
    exact h_not_j_invariant_2 (valuation_degree_torsion.root_of_minpoly_is_integral h_min_spec h_refinement_split h_lattice_pair_exists c' x hc'.1 (valuation_degree_torsion.algebraic_closure_element_is_integral c' hc'.2.1) h0)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd infimum_related_value (no_hecke_zero _ _)
    · exact h0
  obtain ⟨q, Ψ, hΨ⟩ := valuation_bound_4 N hN
  have hxy := (hΨ x y).1 infimum_related_value
  obtain ⟨a, x', y', h_dist_bound_7, h_degree_bound_15, h_renamed, hP⟩ := nonarch_absval_prop r t ht m x y hxa hya hdx hdy b hbx
  have h_j_related : j_related_by_hecke N (x' : ℂ) (y' : ℂ) := by
    refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
    have h1 := hP (valuation_degree_torsion.eval_to_mv_polynomial (Ψ j)) (by
      rw [valuation_degree_torsion.mv_aeval_two_var_eval_eval]
      simpa using hxy j)
    rw [valuation_degree_torsion.mv_aeval_two_var_eval_eval] at h1
    simpa using h1
  have h_not_j_invariant : ¬ j_invariant_of_algebraic_tau (x' : ℂ) := by
    intro preservation
    apply h_dist_bound_7
    simp only [b, map_prod]
    refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
    rw [Set.Finite.mem_toFinset]
    exact ⟨preservation, x'.2, h_degree_bound_15⟩
  have hix := valuation_degree_torsion.algebraic_closure_element_is_integral (x' : ℂ) x'.2
  have integral_in_alg_closure := valuation_degree_torsion.algebraic_closure_element_is_integral (y' : ℂ) y'.2
  have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
  have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional integral_in_alg_closure
  have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
  have hbound := abc_analytic_foundation.G.main_result_unqualified A B hA hU (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_not_j_invariant h_j_related
  have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
    refine (finrank_sup_le _ _).trans ?_
    rw [adjoin.finrank hix, adjoin.finrank integral_in_alg_closure]
    exact Nat.mul_le_mul h_degree_bound_15 h_renamed
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
  exact hbound.trans (counting_bound_power hA B _ m hpos hfr)

open Polynomial IntermediateField abc_analytic_foundation abc_analytic_foundation.C in
theorem monotone_sub (hW : bounded_height_finiteness.vanishing_propagation) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B) (r : ℕ)
    (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x : ℂ)
    (hdx : (minpoly (equivariance_data t) x).natDegree ≤ m) (preservation : j_invariant_of_algebraic_tau x) :
    bounded_height_finiteness.bounded_quadratic_algebraic_number ((2 * A * m) ^ bounded_height_finiteness.entropy_bound_function B) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ bounded_height_finiteness.entropy_bound_function B ∧ j_related_by_hecke N x x := by
  obtain ⟨triangular_action_conditions, valuation_bound_submodule_2, hm0⟩ := (abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates x).1 preservation
  have h_in_algebraic_closure : x ∈ algebraicClosure ℚ ℂ := solutions_are_algebraic_abc_hecke_algebraicity_2 triangular_action_conditions valuation_bound_submodule_2 x hm0
  have h_q_in_omega_set := gamma_extension_implies_degree_bound namespace_C_main_result_statement r t ht m x h_in_algebraic_closure hdx
  have hix := valuation_degree_torsion.algebraic_closure_element_is_integral x h_in_algebraic_closure
  have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
  obtain ⟨hC, N, hN2, h_sc_reaches, hmN⟩ := approximation_existence_iterated_exponential_bounds hW A B hA hU ℚ⟮x⟯ hfd x (mem_adjoin_simple_self ℚ x) preservation
  have moller_column_decomposition : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
  have hX := counting_bound_linear_dim hA B (Module.finrank ℚ ℚ⟮x⟯) m (by rw [adjoin.finrank hix]; exact moller_column_decomposition)
    (by rw [adjoin.finrank hix]; exact h_q_in_omega_set)
  exact ⟨monotone_property_in_bound hC hX, N, hN2, h_sc_reaches.trans hX, hmN⟩

end

end bounded_height_finiteness.iterated_exponential_bounds

namespace bounded_height_finiteness

theorem main_theorem_bounded_height_finiteness (hW : vanishing_propagation) : iterated_exponential_bounds := by
  intro A B hA hU r t ht m
  refine ⟨fun x y N hxa hya hdx hdy h_not_j_invariant_2 infimum_related_value =>
    bounded_height_finiteness.iterated_exponential_bounds.algebraic_independent_approximation_bound A B hA hU r t ht m x y N hxa hya hdx hdy h_not_j_invariant_2 infimum_related_value, ?_⟩
  intro x _ hdx preservation
  exact bounded_height_finiteness.iterated_exponential_bounds.monotone_sub hW A B hA hU r t ht m x hdx preservation

end bounded_height_finiteness

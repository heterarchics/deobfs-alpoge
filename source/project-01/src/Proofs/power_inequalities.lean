import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant

theorem pow_one_twentieth_mul {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast left_kernel_of_one_minus_eps]
  congr 1
  ring

theorem scaled_power_le_pow {c q t w : ℝ} {a k : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) (h_const_apply : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : c * q ^ a ≤ w ^ k :=
  calc c * q ^ a ≤ q * q ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = q ^ (a + 1) := by ring
    _ ≤ q ^ 200 := pow_le_pow_right₀ hq (by omega)
    _ ≤ t := ht
    _ ≤ w := h_const_apply
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem power_le_pow_of_le {q t w : ℝ} {a k : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) (h_const_apply : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : q ^ a ≤ w ^ k :=
  calc q ^ a ≤ q ^ 200 := pow_le_pow_right₀ hq ha
    _ ≤ t := ht
    _ ≤ w := h_const_apply
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem double_le_square_double {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) : 2 * n ≤ (2 * q) ^ 2 := by nlinarith

theorem neg_square_le_linear_neg {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

theorem linear_t_minus_sq_le_neg_linear {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by nlinarith

theorem quad_le_cubic {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

theorem square_exceeds_two {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem opaque_theorem_prop_a_implies_b_c : prop_a_implies_b_c := by
  intro _ pb A d n S b C J t Q hP
  obtain ⟨nilpotent_intertw, is_homogeneous_5, h_third_8, h_exp_nilpotent, exp_nilpotent_intertiner⟩ := pb S b C J t Q hP
  have h_j_ge_twenty : (20 : ℝ) ≤ J := hP.sigma_tendsto_at_top.U36_one_plus_U_bound
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h_pos_2 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by rw [pow_one_twentieth_mul j_squared_eq_neg_one]; norm_num
  have ratio_le_sum_cross : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by rw [pow_one_twentieth_mul j_squared_eq_neg_one]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by rw [pow_one_twentieth_mul j_squared_eq_neg_one]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [pow_one_twentieth_mul j_squared_eq_neg_one, ← Real.rpow_neg j_squared_eq_neg_one]; norm_num
  have j_eq_formula : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [pow_one_twentieth_mul j_squared_eq_neg_one]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg j_squared_eq_neg_one _
  have hρ : (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg j_squared_eq_neg_one _)
  have quadratic_fourier_bound : (S.quadratic_fourier_condition : ℝ) ≤ J ^ (1 / 4 : ℝ) := by rw [hP.num.quadratic_fourier_condition]; exact Nat.floor_le (Real.rpow_nonneg j_squared_eq_neg_one _)
  rw [hu] at hρ h_exp_nilpotent h_third_8
  rw [ratio_le_sum_cross] at quadratic_fourier_bound
  generalize J ^ (1 / 20 : ℝ) = w at hu ratio_le_sum_cross hD hpi j_eq_formula hw0 hρ quadratic_fourier_bound h_exp_nilpotent h_third_8
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hP.q_lower_bound
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ Q := by linarith
  have zero_character_bounded_denominator : (0 : ℝ) < Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := hP.t_lower_bound
  have flat_subproperty_from_valuation_separation : 1 ≤ t := by linarith
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have hb : 20 ≤ b := hP.sigma_tendsto_at_top.b_lower_bound
  have h_pow_leq : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)).trans h_exp_nilpotent
  have h_const_apply : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by norm_num)).trans h_pow_leq
    exact (pow_le_pow_iff_left₀ height_of_finite_family_nonneg hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := flat_subproperty_from_valuation_separation.trans h_const_apply
  have h_ne_zero_7 : 0 < w := by linarith
  have h_lam_nonneg : (0 : ℝ) ≤ S.lam := S.lam.2
  have lam_le_w_sq : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right h_lam_nonneg (one_le_pow₀ flat_subproperty_from_valuation_separation)).trans h_third_8
  have h_extra_60 : (Q : ℝ) ^ 200 ≤ J := by
    rw [j_eq_formula]; exact power_le_pow_of_le integral_valued_implies_bounded_denominator le_rfl ht h_const_apply hw1 (by norm_num)
  have hc₀ : S.c₀ ≤ t ^ 2 := hP.num.c₀
  have c_nonneg_x : 0 ≤ S.c₀ := S.hA.nonneg
  have hcR : S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2 ≤ J := by
    have h1 : t ^ 2 ≤ w ^ 10 := (pow_le_pow_left₀ height_of_finite_family_nonneg h_const_apply 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
      _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by gcongr
      _ = J := by rw [j_eq_formula]; ring
  have hη : S.η = (J ^ 2)⁻¹ := by rw [hP.num.η, inv_pow]
  have power_simplify : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring
  have h_exp_bound_14 : Real.exp (20 * -t) ≤ (J⁻¹) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_nilpotent_intertiner 20
  refine
    { q_lower_bound := hP.q_lower_bound
      n_positive := hP.n_positive
      pair_n_le_m_plus_one := hP.pair_n_le_m_plus_one
      U36_one_plus_U_bound := ?_
      group_order_times_T_power_bound := ?_
      sum_lo_sq_times := ?_
      teichmuller_lift_zero_teichmuller_lift_aggregation := ?_
      tr := ?_
      entropy_bound_m := ?_
      low := ?_
      sieve_constant := ?_
      lemma_nat_inequality := ?_
      normalized_squared_norm := ?_
      root_in_subfield := ?_
      sizes := ?_
      shift_join := ?_
      nodes := ?_ }
  ·
    show (Q : ℝ) ^ 60 ≤ J
    exact (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)).trans h_extra_60
  ·
    show (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    calc (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 20 := le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
      _ ≤ S.lam := is_homogeneous_5
  · obtain ⟨nat_index_eq, pair_two_eq_add, -, pair_four_eq_neg⟩ := hP.num.sum_lo_sq_times
    exact ⟨nat_index_eq, pair_two_eq_add, pair_four_eq_neg⟩
  ·
    show 0 ≤ S.teichmuller_lift_zero_teichmuller_lift_aggregation ∧ S.teichmuller_lift_zero_teichmuller_lift_aggregation * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := hP.num.teichmuller_lift_zero_teichmuller_lift_aggregation
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast hP.pair_n_le_m_plus_one
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q := Real.sqrt_le_iff.2 ⟨by positivity, double_le_square_double hn integral_valued_implies_bounded_denominator⟩
    have poly_pow_bound : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      scaled_power_le_pow (by linarith) integral_valued_implies_bounded_denominator (by norm_num) ht le_rfl flat_subproperty_from_valuation_separation (by norm_num)
    calc S.teichmuller_lift_zero_teichmuller_lift_aggregation * (Q : ℝ) ^ 2 ≤ (√(2 * (n : ℝ)) * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ)     ^ 63) := by ring
          _ ≤ S.lam * t ^ 2 := mul_le_mul_of_nonneg_left poly_pow_bound h_lam_nonneg
  ·
    show S.sqrt_eight_lambda_eta ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    have h_q_pow_le_j_sq : (Q : ℝ) ^ 60 ≤ J ^ 2 :=
      ((pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)).trans h_extra_60).trans (le_self_pow₀ hJ1 (by norm_num))
    refine ⟨?_, ?_⟩
    · unfold chain_threshold_structure.sqrt_eight_lambda_eta
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        scaled_power_le_pow (by linarith) integral_valued_implies_bounded_denominator (by norm_num) ht h_const_apply hw1 (by norm_num)
      calc 8 * (S.quadratic_fourier_condition : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [j_eq_formula, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity)     (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q     : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) h_q_pow_le_j_sq
  ·
    show 2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have h_q_pow_le_t_2 : 2 * (Q : ℝ) ^ 60 ≤ t ^ 1 :=
      scaled_power_le_pow (by linarith) integral_valued_implies_bounded_denominator (by norm_num) ht le_rfl flat_subproperty_from_valuation_separation (by norm_num)
    calc 2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t ^ 1 := by gcongr
      _ = w ^ 10 * t ^ 3 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ height_of_finite_family_nonneg h_const_apply 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [j_eq_formula]; ring
  ·
    show Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.quadratic_fourier_condition ∧ (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.data_structure_height_bounds_and_theta_series_approximation ∧
      J ≤ J ^ 2 ∧ (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    have h3 : (Q : ℝ) ^ 60 ≤ w ^ 3 := power_le_pow_of_le integral_valued_implies_bounded_denominator (by norm_num) ht h_const_apply hw1 (by norm_num)
    have one_le_pow_eighteen : (Q : ℝ) ^ 60 ≤ w ^ 18 := power_le_pow_of_le integral_valued_implies_bounded_denominator (by norm_num) ht h_const_apply hw1 (by norm_num)
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · rw [hP.num.quadratic_fourier_condition]
      apply Nat.le_floor
      push_cast
      rw [ratio_le_sum_cross]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by gcongr
        _ = w ^ 5 := by ring
    · rw [hP.num.data_structure_height_bounds_and_theta_series_approximation]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by gcongr
        _ = J * J ^ 2 := by rw [j_eq_formula]; ring
        _ = J ^ 3 := by ring
    · rw [hP.num.lam]
      have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := hP.num.lam ▸ lam_le_w_sq
      exact_mod_cast Nat.le_floor hc
  ·
    show 0 ≤ S.sieve_constant ∧ S.sieve_constant ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have h_sieve_inequality : S.sieve_constant = 4 * (J ^ 3 + S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      unfold chain_threshold_structure.sieve_constant; rw [hP.num.data_structure_height_bounds_and_theta_series_approximation, hη]
    refine ⟨?_, ?_, ?_⟩
    · rw [h_sieve_inequality]
      exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg c_nonneg_x (sq_nonneg _)))) (by positivity)
    · rw [h_sieve_inequality, div_le_iff₀ (by positivity), mul_comm (J ^ 6), power_simplify]
      have modular_estimates : J ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
      calc 4 * (J ^ 3 + S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2) ≤ 4 * (J ^ 3 + J ^ 3) := by gcongr; exact hcR.trans modular_estimates
        _ = 8 * J ^ 3 := by ring
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · rw [hη, power_simplify]
      have h_pow_le_pow_11 : (Q : ℝ) ^ 20 ≤ J ^ 2 :=
        ((pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)).trans h_extra_60).trans (le_self_pow₀ hJ1 (by norm_num))
      calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by gcongr
        _ = J ^ 4 := by ring
  ·
    show (Q : ℝ) ^ 60 * J ^ 6 < S.W.card
    have hcard : J ^ 9 / 2 ≤ S.W.card := hP.num.card
    have h_div_le_self : (Q : ℝ) ^ 60 ≤ J := (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)).trans h_extra_60
    have h2 : 2 * J ^ 7 < J ^ 9 := by
      have hJ2 : (2 : ℝ) < J ^ 2 := square_exceeds_two h_j_ge_twenty
      calc 2 * J ^ 7 < J ^ 2 * J ^ 7 := mul_lt_mul_of_pos_right hJ2 (by positivity)
        _ = J ^ 9 := by ring
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by linarith
      _ ≤ S.W.card := hcard
  ·
    show 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.linear_poly_t - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have q_pow_60_le_w_pow_390 : (Q : ℝ) ^ 60 ≤ w ^ 390 := power_le_pow_of_le integral_valued_implies_bounded_denominator (by norm_num) ht h_const_apply hw1 (by norm_num)
      have w_ne_zero_2 : w ≠ 0 := h_ne_zero_7.ne'
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * ((w ^ 20)⁻¹) ^ 20 := by
            gcongr
            rw [← j_eq_formula]; exact h_exp_bound_14
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp <;> ring
    refine ⟨Real.rpow_pos_of_pos h_pos_2 _, ?_, ?_⟩
    · refine le_trans ?_ hfin
      gcongr
      exact neg_square_le_linear_neg (by linarith)
    · refine le_trans ?_ hfin
      gcongr
      rw [hP.num.linear_poly_t]
      exact linear_t_minus_sq_le_neg_linear hP.sigma_tendsto_at_top.t_lower_bound.2.1 height_of_finite_family_nonneg
  ·
    show 0 ≤ t ^ 2 ∧ 0 ≤ S.linear_poly_t ∧ t ^ 2 + S.linear_poly_t ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ size_offset_main_implication_chain_2 J t Q ∧ size_offset_main_implication_chain_2 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have h4 : t ^ 4 ≤ J := by
      rw [j_eq_formula]
      exact (pow_le_pow_left₀ height_of_finite_family_nonneg h_const_apply 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
    have height_of_triple_le_sum : t ^ 2 + 11 * t ≤ t ^ 3 := quad_le_cubic nilpotent_intertw
    refine ⟨sq_nonneg t, by rw [hP.num.linear_poly_t]; linarith, ?_, le_rfl, ?_⟩
    · rw [hP.num.linear_poly_t, le_div_iff₀ (by positivity)]
      have h_div_le_self : (Q : ℝ) ^ 60 ≤ t := (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)).trans ht
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by gcongr
        _ = t ^ 4 := by ring
        _ ≤ J := h4
    · unfold size_offset_main_implication_chain_2
      have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 1 :=
        scaled_power_le_pow (by linarith) integral_valued_implies_bounded_denominator (by norm_num) ht le_rfl flat_subproperty_from_valuation_separation (by norm_num)
      have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 1 := by gcongr
          _ = t ^ 3 := by ring
          _ ≤ t ^ 4 := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by norm_num)
          _ ≤ J := h4
      linarith
  ·
    show t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 → size_offset_main_implication_chain_2 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [hP.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P h_meromorphic_entries
    obtain ⟨p1, p2⟩ := hP.num.shift_join P h_meromorphic_entries
    refine ⟨?_, p2⟩
    show (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have h_compat_2 : (S.lam : ℝ) ≤ J := by
      rw [j_eq_formula]; exact lam_le_w_sq.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ h_lam_nonneg h_compat_2 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    show 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : 100 ≤ Q := hP.q_lower_bound
      calc 2 ≤ Q := by omega
        _ ≤ Q ^ 122 := Nat.le_self_pow (by norm_num) Q
    · apply Nat.le_floor
      push_cast
      have h_q_pow_le_t : (Q : ℝ) ^ 122 ≤ t := (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)).trans ht
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)
        _ ≤ w ^ 2 := h_exp_nilpotent
    · push_cast
      rw [hD, j_eq_formula]
      have h_pow_le_3 : (Q : ℝ) ^ 122 ≤ w ^ 15 := power_le_pow_of_le integral_valued_implies_bounded_denominator (by norm_num) ht h_const_apply hw1 (by norm_num)
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by gcongr
        _ = (w ^ 20) ^ 2 := by ring

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth

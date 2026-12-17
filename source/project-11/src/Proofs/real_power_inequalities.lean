import Proofs.decaying_lambda_sequence

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace construction_hypothesis
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {S : siegel_lemma_data_multivariate_polynomial_homogeneous d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

private theorem real_pow_half_iterate {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast left_kernel_of_one_minus_eps]
  ring_nf

private theorem power_leq_t_via_200 {q t : ℝ} {a : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) : q ^ a ≤ t :=
  (pow_le_pow_right₀ hq ha).trans ht

private theorem coeff_times_power_leq_t {c q t : ℝ} {a : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) : c * q ^ a ≤ t :=
  calc c * q ^ a ≤ q * q ^ a := by gcongr
    _ = q ^ (a + 1) := (pow_succ' q a).symm
    _ ≤ t := power_leq_t_via_200 hq (by         omega) ht

private theorem linear_leq_square_bound {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) :
    2 * n ≤ (2 * q) ^ 2 := by
  nlinarith

private theorem neg_square_leq_linear {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

private theorem mixed_quadratic_bound {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by
  nlinarith

private theorem poly_ineq_t_cubed {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

private theorem sq_gt_two_when_J_ge_20 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem liouville_type_bound (h : construction_hypothesis S b C J t Q) :
    4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧
      t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast h.q_lower_bound
  have nilpotent_intertw : (4000 : ℝ) ≤ t :=
    calc (4000 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ t := h.t_lower_bound
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.lam_ge_100.b_lower_bound
  have is_homogeneous_2 : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have h_norm_pos : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have : t ^ b * 2 ≤ t ^ b * t := by gcongr; linarith
    rw [pow_succ]
    linarith [one_le_pow₀ (n := b) height_eq_one_when_in_ring]
  have bounded_integral_power_and_root : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := by
    have hp : (t ^ (b + 30)) ^ 10 ≤ J := by rw [← pow_mul, Nat.mul_comm]; exact h.lam_ge_100.h_growth_bound_4
    calc t ^ (b + 30) = ((t ^ (b + 30)) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := by gcongr
      _ = J ^ (1 / 10 : ℝ) := by norm_num
  have left_kernel_of_one_minus_eps : 0 < J := by linarith [h.lam_ge_100.j_lower_bound_2]
  refine ⟨nilpotent_intertw, (pow_le_pow_right₀ height_eq_one_when_in_ring hb).trans is_homogeneous_2, ?_, bounded_integral_power_and_root, ?_⟩
  · calc (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := by gcongr
      _ = t ^ (b + 30) := by ring
      _ ≤ J ^ (1 / 10 : ℝ) := bounded_integral_power_and_root
  · rw [Real.exp_neg]
    exact inv_anti₀ left_kernel_of_one_minus_eps ((Real.exp_log left_kernel_of_one_minus_eps).symm.le.trans (Real.exp_le_exp.2 h.lam_ge_100.log2_le_level))

theorem from_parameter_inequality_bounds_2 (h : construction_hypothesis S b C J t Q) : (default_construction S b J t Q).parameter_constraints_decaying_lambda_parameters := by
  obtain ⟨nilpotent_intertw, is_homogeneous_2, h_third, h_exp_nilpotent, exp_nilpotent_intertiner⟩ := h.liouville_type_bound
  have h_j_ge_twenty : (20 : ℝ) ≤ J := h.lam_ge_100.j_lower_bound_2
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [real_pow_half_iterate j_squared_eq_neg_one]; norm_num
  have boolean_component_weight : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by
    rw [real_pow_half_iterate j_squared_eq_neg_one]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by
    rw [real_pow_half_iterate j_squared_eq_neg_one]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [real_pow_half_iterate j_squared_eq_neg_one, ← Real.rpow_neg j_squared_eq_neg_one]; norm_num
  have j_eq_formula : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [real_pow_half_iterate j_squared_eq_neg_one]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg j_squared_eq_neg_one _
  have quadratic_fourier_bound : (S.sum_abs_finset : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
    rw [h.num.sum_abs_finset]; exact Nat.floor_le (Real.rpow_nonneg j_squared_eq_neg_one _)
  rw [hu] at h_exp_nilpotent h_third
  rw [boolean_component_weight] at quadratic_fourier_bound
  generalize J ^ (1 / 20 : ℝ) = w at hu boolean_component_weight hD hpi j_eq_formula hw0 quadratic_fourier_bound h_exp_nilpotent h_third
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h.q_lower_bound
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := h.t_lower_bound
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have hb : 20 ≤ b := h.lam_ge_100.b_lower_bound
  have h_pow_leq : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)).trans h_exp_nilpotent
  have h_const_apply : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)).trans h_pow_leq
    exact (pow_le_pow_iff_left₀ height_of_finite_family_nonneg hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := height_eq_one_when_in_ring.trans h_const_apply
  have hwk : ∀ {k : ℕ}, k ≠ 0 → t ≤ w ^ k := fun hk => h_const_apply.trans (le_self_pow₀ hw1 hk)
  have h_lam_nonneg : (0 : ℝ) ≤ S.lam := S.lam.2
  have lam_le_w_sq : (S.lam : ℝ) ≤ w ^ 2 := (le_mul_of_one_le_right h_lam_nonneg (one_le_pow₀ height_eq_one_when_in_ring)).trans h_third
  have h_extra_14 : (Q : ℝ) ^ 60 ≤ J := by
    rw [j_eq_formula]; exact (power_leq_t_via_200 integral_valued_implies_bounded_denominator (by norm_num) ht).trans (hwk (by norm_num))
  have hc₀ : S.degree_bound_formula_smooth_frame_approximation_height_bounds ≤ t ^ 2 := h.num.degree_bound_formula_smooth_frame_approximation_height_bounds
  have hη : S.η = (J ^ 2)⁻¹ := by rw [h.num.η, inv_pow]
  have power_simplify : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by field_simp
  have galois_descent_main_group_action_analytic_chart_data : t ^ 4 ≤ J := by
    rw [j_eq_formula]
    exact (pow_le_pow_left₀ height_of_finite_family_nonneg h_const_apply 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
  refine
    { q_lower_bound := h.q_lower_bound
      n_positive := h.n_positive
      pair_n_le_m_plus_one := h.pair_n_le_m_plus_one
      U36_one_plus_U_bound := h_extra_14
      lambda_bound_2 := ((power_leq_t_via_200 integral_valued_implies_bounded_denominator (by norm_num) ht).trans
        (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))).trans is_homogeneous_2
      sqrt_three_tau_power_plus_tau_h := ?_
      sqrt_scale_product := ?_
      trace := ?_
      error_term_def := ?_
      low := ?_
      sieve_constant := ?_
      lemma_nat_inequality := ?_
      normalized_squared_norm := ?_
      good_seq_iterated_bound := ?_
      selector_in_set := ?_
      min_formula := ?_
      nodes := ?_ }
  · obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, -, pair_four_eq_neg_2⟩ := h.num.sqrt_three_tau_power_plus_tau_h
    exact ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, pair_four_eq_neg_2⟩
  ·
    change 0 ≤ S.expr_c_sqrt_scale_product ∧ S.expr_c_sqrt_scale_product * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := h.num.expr_c_sqrt_scale_product
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast h.pair_n_le_m_plus_one
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q :=
      Real.sqrt_le_iff.2 ⟨by positivity, linear_leq_square_bound hn integral_valued_implies_bounded_denominator⟩
    have poly_pow_bound : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      (coeff_times_power_leq_t (by linarith) integral_valued_implies_bounded_denominator (by norm_num) ht).trans (le_self_pow₀ height_eq_one_when_in_ring two_ne_zero)
    calc S.expr_c_sqrt_scale_product * (Q : ℝ) ^ 2 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by
          gcongr; exact e1.trans (by gcongr)
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ) ^ 63) := by
              ring
          _ ≤ S.lam * t ^ 2 := by gcongr
  ·
    change S.beta_real_definition ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨?_, ?_⟩
    · unfold siegel_lemma_data_multivariate_polynomial_homogeneous.beta_real_definition
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        (coeff_times_power_leq_t (by linarith) integral_valued_implies_bounded_denominator (by norm_num) ht).trans (hwk (by norm_num))
      calc 8 * (S.sum_abs_finset : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [j_eq_formula, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (h_extra_14.trans (le_self_pow₀ hJ1 two_ne_zero))
  ·
    change 2 * S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have h_q_pow_le_t_2 : 2 * (Q : ℝ) ^ 60 ≤ t := coeff_times_power_leq_t (by linarith) integral_valued_implies_bounded_denominator (by norm_num) ht
    calc 2 * S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.degree_bound_formula_smooth_frame_approximation_height_bounds *
        (S.sum_abs_finset : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by
          ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t := by gcongr
      _ = t ^ 3 * w ^ 10 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ height_of_finite_family_nonneg h_const_apply 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [j_eq_formula]; ring
  ·
    change Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.sum_abs_finset ∧
      (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.eval_with_offset ∧ J ≤ J ^ 2 ∧
      (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [h.num.sum_abs_finset, boolean_component_weight]
      apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by
            gcongr
            · exact (power_leq_t_via_200 integral_valued_implies_bounded_denominator (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = w ^ 5 := by ring
    · rw [h.num.eval_with_offset]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by
            gcongr
            · exact (power_leq_t_via_200 integral_valued_implies_bounded_denominator (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = J ^ 3 := by rw [j_eq_formula]; ring
    · have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := h.num.lam ▸ lam_le_w_sq
      rw [h.num.lam]
      exact_mod_cast Nat.le_floor hc
  ·
    change 0 ≤ S.alpha_real_definition ∧ S.alpha_real_definition ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hcR : S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2 ≤ J ^ 3 :=
      calc S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
        _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by
          gcongr
          exact (pow_le_pow_left₀ height_of_finite_family_nonneg h_const_apply 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
        _ = J := by rw [j_eq_formula]; ring
        _ ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
    have h_sieve_inequality : S.alpha_real_definition = 4 * (J ^ 3 + S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2) / (J ^
        2)⁻¹ := by
      unfold siegel_lemma_data_multivariate_polynomial_homogeneous.alpha_real_definition; rw [h.num.eval_with_offset, hη]
    rw [h_sieve_inequality, hη, power_simplify]
    have c_nonneg_x : 0 ≤ S.degree_bound_formula_smooth_frame_approximation_height_bounds := S.height_basic_properties_hold.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J ^ 6), power_simplify]
      calc 4 * (J ^ 3 + S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2) ≤ 8 * J ^ 3 := by linarith
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by
            gcongr
            exact ((pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)).trans h_extra_14).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.prime_count_in_range.card
    have hcard : J ^ 9 / 2 ≤ S.prime_count_in_range.card := h.num.j_pow_div_le_card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by
        have : 2 * J ^ 7 < J ^ 2 * J ^ 7 := by gcongr; exact sq_gt_two_when_J_ge_20 h_j_ge_twenty
        linarith [show J ^ 2 * J ^ 7 = J ^ 9 by ring]
      _ ≤ S.prime_count_in_range.card := hcard
  ·
    change 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.homog_poly_degree - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have h_exp_bound_6 : Real.exp (20 * -t) ≤ (w ^ 20)⁻¹ ^ 20 := by
      rw [← j_eq_formula, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have q_pow_60_le_w_pow_390 : (Q : ℝ) ^ 60 ≤ w ^ 390 :=
        (power_leq_t_via_200 integral_valued_implies_bounded_denominator (by norm_num) ht).trans (hwk (by norm_num))
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * (w ^ 20)⁻¹ ^ 20 := by gcongr
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact neg_square_leq_linear (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.homog_poly_degree]
      exact mixed_quadratic_bound h.lam_ge_100.growth_bound.2.1 height_of_finite_family_nonneg
  ·
    change 0 ≤ t ^ 2 ∧ 0 ≤ S.homog_poly_degree ∧ t ^ 2 + S.homog_poly_degree ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ size_offset_diophantine_approximation_construction J t Q ∧
        size_offset_diophantine_approximation_construction J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have max_coefficient_norm : t ^ 2 + 11 * t ≤ t ^ 3 := poly_ineq_t_cubed nilpotent_intertw
    refine ⟨sq_nonneg t, by rw [h.num.homog_poly_degree]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.homog_poly_degree, le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by
            gcongr; exact power_leq_t_via_200 integral_valued_implies_bounded_denominator (by norm_num) ht
        _ = t ^ 4 := by ring
        _ ≤ J := galois_descent_main_group_action_analytic_chart_data
    · have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12 : 2 * (Q : ℝ) ^ 12 ≤ t := coeff_times_power_leq_t (by linarith) integral_valued_implies_bounded_denominator (by norm_num) ht
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 2 := by gcongr; exact h12.trans (le_self_pow₀ height_eq_one_when_in_ring two_ne_zero)
          _ = t ^ 4 := by ring
          _ ≤ J := galois_descent_main_group_action_analytic_chart_data
      unfold size_offset_diophantine_approximation_construction
      linarith
  ·
    change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 →
      size_offset_diophantine_approximation_construction J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P h_meromorphic_entries
    obtain ⟨p1, p2⟩ := h.num.prime_factor_bound P h_meromorphic_entries
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have h_compat_2 : (S.lam : ℝ) ≤ J := by
      rw [j_eq_formula]; exact lam_le_w_sq.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := by gcongr
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    have h_q_pow_le_t : (Q : ℝ) ^ 122 ≤ t := power_leq_t_via_200 integral_valued_implies_bounded_denominator (by norm_num) ht
    refine ⟨(show 2 ≤ Q by have := h.q_lower_bound; omega).trans (Nat.le_self_pow (by norm_num) Q), ?_, ?_⟩
    · apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)
        _ ≤ w ^ 2 := h_exp_nilpotent
    · push_cast
      rw [hD, j_eq_formula]
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by
            gcongr; exact h_q_pow_le_t.trans (hwk (by norm_num))
        _ = (w ^ 20) ^ 2 := by ring

end construction_hypothesis

end multivariate_polynomial_homogeneous.scale_params

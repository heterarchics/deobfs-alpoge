import Proofs.sieve_bilinear_implication
import Proofs.master_conjunction_placeholder
import Proofs.axiom_conjunction_holds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

open NumberField Module

private theorem real_pow_fractional_identity {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul left_kernel_of_one_minus_eps]
  congr 1
  ring

private theorem omega_degree_bound (F : Type) [Field F] [NumberField F] (Ω : bounded_basis_structure F) :
    Ω.r ≤ bit_decode F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem condition_j_equivalence_main_estimates_and_descent : condition_j_as_parameter_bounds := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, is_homogeneous, -, quadratic_fourier_bound, h_sum_le_height, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.lam_ge_100.b_lower_bound
  have alternative_bound_from_bundle_holds : 11 * (n : ℝ) + 20 ≤ t := h.lam_ge_100.t_lower_bound.2.1
  have t_lower_bound_3 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by linarith
  have h_j_ge_twenty : (20 : ℝ) ≤ J := h.lam_ge_100.U36_one_plus_U_bound
  have j_squared_eq_neg_one : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.lam_ge_100.growth_bound_ineq
  have h_lam_eq : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [is_homogeneous]
  have l_ne_one : t ^ b ≤ (S.lam : ℝ) := by rw [h_lam_eq, h.num.lam]; exact Nat.le_ceil _
  have linear_le_tower : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h_lam_eq, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) height_eq_one_when_in_ring]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have house_pow_le_pow_house (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, real_pow_fractional_identity j_squared_eq_neg_one.le]
  have height_sum_bound_4 : J = c ^ 20 := by
    rw [← house_pow_le_pow_house 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [height_sum_bound_4]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have norm_inv_two_complex_le_one : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) t_lower_bound_3 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have w_fourier_bound : (S.quadratic_fourier_condition : ℝ) ≤ c ^ 5 := by
    rw [quadratic_fourier_bound, h.num.quadratic_fourier_condition, ← house_pow_le_pow_house 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have c_pow_four_le_fourier : c ^ 4 ≤ (S.quadratic_fourier_condition : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← house_pow_le_pow_house 5 (1 / 4) (by norm_num), ← h.num.quadratic_fourier_condition, ← quadratic_fourier_bound, house_pow_le_pow_house 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have filter_eval_clear_denominator : S.entropy_bound_m ≤ c ^ 12 := by
    have hsq : (S.quadratic_fourier_condition : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) w_fourier_bound 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [algebraic_cocycle_data.entropy_bound_m, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left norm_inv_two_complex_le_one (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have h_entropy_nonneg : 0 ≤ S.entropy_bound_m := by rw [algebraic_cocycle_data.entropy_bound_m, hc₀]; positivity
  have entropy_bound_le_cubed : S.entropy_bound_m ≤ J ^ 3 := by
    rw [height_sum_bound_4, ← pow_mul]
    exact filter_eval_clear_denominator.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_sq_le : (S.quadratic_fourier_condition : ℝ) ≤ J := by
    rw [height_sum_bound_4]; exact w_fourier_bound.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.q_lower_bound.2.1
  have h_factorization_4 (r : ℕ) (hr : r ≤ 40 * n * bit_decode A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have term_uyacnv : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.q_lower_bound.1; omega))
      (by have := h.par.q_lower_bound.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ height_eq_one_when_in_ring hb).trans l_ne_one, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    alternative_bound_from_bundle_holds⟩
  ·
    rw [house_pow_le_pow_house 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right linear_le_tower (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log j_squared_eq_neg_one).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.lam_ge_100.log2_le_level
    rw [Real.exp_neg]
    exact inv_anti₀ j_squared_eq_neg_one hle
  ·
    simpa using h_factorization_4 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ term_uyacnv
      _ ≤ U := h_factorization_4 G.r G.r_le
  ·
    exact (omega_degree_bound A.F Ω).trans h.par.degree.1
  ·
    rw [house_pow_le_pow_house 12 (3 / 5) (by norm_num)]
    exact filter_eval_clear_denominator
  ·
    rw [algebraic_cocycle_data.sieve_constant, h_sum_le_height, hη, h.num.hensel_lift_main, h.num.η]
    positivity
  ·
    rw [algebraic_cocycle_data.sieve_constant, h_sum_le_height, hη, h.num.hensel_lift_main, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [algebraic_cocycle_data.sqrt_eight_lambda_eta, hη, h.num.η]
    have max_coefficient_norm : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left t_lower_bound_3 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.quadratic_fourier_condition : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.quadratic_fourier_condition : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ j_squared_eq_neg_one (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : normalized_log_discriminant_algebraic_number_theory_minkowski A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have threshold_le_u : 0 ≤ threshold_H A.F n := by unfold threshold_H; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.q_lower_bound.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ log_three_times_bound_plus_house A.F + complexity_bound_constant A.F + threshold_H A.F n
      · nlinarith
      · linarith
    have cubic_bound : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left h_j_ge_twenty (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [house_pow_le_pow_house 4 (1 / 5) (by norm_num)]
    exact c_pow_four_le_fourier
  ·
    rw [house_pow_le_pow_house 5 (1 / 4) (by norm_num)]
    exact w_fourier_bound

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

section

open NumberField

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

private theorem normalized_log_discriminant_nonneg_main_estimates_and_descent_2 (F : Type) [Field F] [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem count_scaled {n Q V a b : ℕ} (hn : 0 < n) (n_lt_q : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left n_lt_q 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem opaque_condition_j_holds : five_hypothesis_chain_prop := by
  intro diophantine_approximation_main_result_diophantine_approximation_main_9 h_intro_28 h_exists_base hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨dioph_component, ball_subset_x, -⟩, -⟩ := diophantine_approximation_main_result_diophantine_approximation_main_9 h
  obtain ⟨⟨hQ, hn, n_lt_q, hV, htU⟩, ⟨-, hpU, -⟩, h_factorization_4, -, ⟨hH, hds, h_diff_det_2, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := h_factorization_4 G.r G.r_le
  have fiber_count_indexed : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (count_scaled hn n_lt_q hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ fiber_count_indexed
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have extension_defect : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans dioph_component
  have lower_bound_u : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans dioph_component
  have h_u_pow_four : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ extension_defect (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ extension_defect (by norm_num)).trans h_u_pow_four
  have ht : (100 : ℝ) ≤ t := lower_bound_u.trans hUt
  have hK : 4 ≤ E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530 := by
    unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates
    omega
  have h_pow_le_j : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have h_log_disc_nonneg : 0 ≤ complexity_bound_constant A.F := (normalized_log_discriminant_nonneg_main_estimates_and_descent_2 A.F).trans h_diff_det_2
  have valuation_subring_integral_2 : 0 ≤ threshold_H A.F n := by unfold threshold_H; positivity
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have h_vol_lower_bound : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have j_squared_eq_neg_one : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans h_pow_le_j
  have vj_nonneg : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, valuation_subring_integral_2, ?_, hds⟩, ⟨?_, fiber_count_indexed⟩, h_exists_base h _ ?_, fun i hi => ?_⟩
  ·
    have filtration_weight : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast n_lt_q) 5
    have h_pow_ineq : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ h_q_plus_one_bound (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have h_one_le_pow_4 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ h_q_plus_one_bound
    have hX : 0 ≤ log_three_times_bound_plus_house A.F + complexity_bound_constant A.F + threshold_H A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + complexity_bound_constant A.F + 2 * threshold_H A.F n ≤
        2 * (Q : ℝ) ^ 5 * (log_three_times_bound_plus_house A.F + complexity_bound_constant A.F + threshold_H A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right filtration_weight hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (log_three_times_bound_plus_house A.F + complexity_bound_constant A.F + threshold_H A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right h_pow_ineq hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + complexity_bound_constant A.F + 2 * threshold_H A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) ball_subset_x
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold exponent_set
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have h_rank_plus_one : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast ball_subset_x
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h_scaled_bound : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have height_of_pair_u_one : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) height_of_pair_u_one
    have existence_special_eigenvector : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) height_of_pair_u_one]
    have max_coefficient_norm : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have h_mul_le_mul_2 : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right h_vol_lower_bound j_squared_eq_neg_one
    have H_product_rule : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    refine hInt (auxiliary_tuple_construction S V U J t) (h_intro_28 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => h_exists_base h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold exponent_set
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField

private theorem weighted_sum_bound_main_estimates_and_descent_2 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    measure_minkowski_constructions.top_val n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold measure_minkowski_constructions.top_val
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem filtered_prime_card_bound (h_intro_12 : prime_splitting_finiteness) {A : masking_structure} (W : Finset A.pair_type_of_A_F)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.pair_type_of_A_F) : Set A.pair_type_of_A_F).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.pair_type_of_A_F) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (h_intro_12 A.F).1 q _
  unfold masking_structure.dim
  exact_mod_cast key

private theorem exponential_decay_bound_main_estimates_and_descent {t J : ℝ} (left_kernel_of_one_minus_eps : 100 ≤ J) (exp_nilpotent_intertiner : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have h_pos : 0 < J := by linarith
  have h_inv_nonneg : 0 ≤ J⁻¹ := inv_nonneg.2 h_pos.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) left_kernel_of_one_minus_eps
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le exp_nilpotent_intertiner 10
  have eval_rename_sum_inr_eq_aeval_map : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have bounded_rational_projection_from_linear_map : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem power_inequality_J {J : ℝ} (left_kernel_of_one_minus_eps : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have h_pos : 0 < J := by linarith
  have witness_not_subset : 2 ≤ √J := (Real.le_sqrt (by norm_num) h_pos.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add h_pos]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos h_pos 5]

private theorem rational_sqrt_t_bound {t U n : ℝ} (hU : 100 ≤ U) (ten_n_le_u : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have u_pos_at_places : 0 < U := by linarith
  have extension_defect : 1 ≤ U := by linarith
  have height_eq_one_when_in_ring : 1 ≤ t := (one_le_pow₀ extension_defect).trans hUt
  have h_t_pos : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨u_pos_at_places.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ extension_defect (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_t_pos (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_t_pos (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
  have eval_rename_sum_inr_eq_aeval_map : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ u_pos_at_places.le hsq h_t_pos (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
  have h_four_le_pow : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ extension_defect (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos u_pos_at_places 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right h_four_le_pow (by positivity)
      _ = U ^ 60 := by ring
  have bounded_rational_projection_from_linear_map : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ h_t_pos (by positivity)]
    linarith
  have bounded_height_and_index_main_implication : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem admissible_D_bound {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (ten_n_le_u : 10 * n ≤ U) (hUt : U ≤ t)
    (h_nonneg_expression : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (left_kernel_of_one_minus_eps : 0 ≤ J) (hV : 1 ≤ V) (norm_nonneg_z : 0 ≤ z)
    (h_mem_u : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have u_pos_at_places : 0 < U := by linarith
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have h_t_pos : 0 < t := by linarith
  have h_mul_le_mul_2 : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have left_kernel_of_one_minus_eps : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have h_log_height_nonneg_3 : 0 ≤ X := by positivity
  have log_height_nonneg : 0 ≤ X / U ^ 3 := by positivity
  have half_pow_sq : 3 ≤ √t := (Real.le_sqrt (by norm_num) h_t_pos.le).2 (by linarith)
  have h_factorial_ne_zero : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 half_pow_sq
    linarith
  have h_linear_inequality : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ h_nonneg_expression (by positivity)) h_mem_u norm_nonneg_z (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have scaled_lambda_le_2 : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ u_pos_at_places.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)
  have h_ratio_bound_3 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left h_log_height_nonneg_3 (by positivity) scaled_lambda_le_2
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans h_linear_inequality) h_factorial_ne_zero
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem condition_l_main_result : condition_l_proposition := by
  classical
  intro h_intro_12 h_intro_49 diophantine_approximation_main_result_diophantine_approximation_main_9 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z morphism_evaluation_at_points
  dsimp only [auxiliary_tuple_construction, auxiliary_structure_sieve_bilinear_intersection_axioms.h, auxiliary_structure_sieve_bilinear_intersection_axioms.ε]
  obtain ⟨-, -, exp_nilpotent_intertiner, ⟨dioph_component, -, -⟩, -, -, -, -, -, -, -, -⟩ := diophantine_approximation_main_result_diophantine_approximation_main_9 hpre
  obtain ⟨hzt, -, h_mem_u⟩ := (h_intro_49 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨h_q_ge_100, -, n_lt_q, h_vol_lower_bound, hUt⟩ := hpre.par.q_lower_bound
  have h_pow_le_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans dioph_component
  have ten_n_le_u : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) n_lt_q
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := h_pow_le_2
  have prime_le_pb : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have lower_bound_u : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have extension_defect : (1 : ℝ) ≤ U := by linarith
  have h_ten_n_le_u : 10 * (n : ℝ) ≤ U := by exact_mod_cast ten_n_le_u
  have u_le_t : (U : ℝ) ≤ t := (le_self_pow₀ extension_defect (by norm_num)).trans hUt
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by linarith
  have hKW : E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530 ≠ 0 := by unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates; omega
  have htJ : t ≤ J := (le_self_pow₀ height_eq_one_when_in_ring hKW).trans hpre.par.level.2.1
  have h_hundred_le_j : (100 : ℝ) ≤ J := by linarith
  have h_pos : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have derivation_valuation_transfer_from_hypotheses : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ height_eq_one_when_in_ring
  have z_in_sizes : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, evaluate_at_onepoint, h_mem_filter_2, -, hD, h_mem_4⟩ := E.homogeneous_eval_membership_relation.combined_approximation_property_holds.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.lam_ge_100 (fun _ => ⟨z_in_sizes, E.all_axioms_conjunction_holds.2.1 Z _ 0 morphism_evaluation_at_points ()⟩) (Real.rpow_nonneg h_pos.le _) derivation_valuation_transfer_from_hypotheses hst
  obtain ⟨box_witness_2, box_witness, hD'⟩ := S.f_is_additive.box.ext y₀ _ evaluate_at_onepoint h_mem_filter_2
  have is_homogeneous : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.filter_from_extension y₀, _, ⟨box_witness_2, box_witness, hD'.trans ?_⟩, ?_⟩
  · rw [is_homogeneous]
    have norm_nonneg_z : 0 ≤ z := (sq_nonneg t).trans hzt
    have top_val_eq : ∑ α : Unit, measure_minkowski_constructions.top_val n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := weighted_sum_bound_main_estimates_and_descent_2 S₀.kappa_nonneg (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 norm_nonneg_z
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (admissible_D_bound lower_bound_u h_ten_n_le_u u_le_t S₀.kappa_nonneg
      (hpre.num.sum_lo_sq_times.2.1.trans hpre.num.sum_lo_sq_times.2.2.2) h_pos.le hV1 norm_nonneg_z h_mem_u top_val_eq)
  · obtain ⟨B, card_b_le_g, hB⟩ := h_mem_4
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP theta_in_nonunits => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.dim_ge_one
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            filtered_prime_card_bound h_intro_12 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right card_b_le_g hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (power_inequality_J (by linarith)) hdim
    · unfold polynomial_vanishes_on_weight_matrix matrix_submodule_retraction
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have h_not_in_b : P.1 ∉ B := fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)
      have good_poly_approx : E.good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (exponential_decay_bound_main_estimates_and_descent h_hundred_le_j exp_nilpotent_intertiner)⟩
      have h1 : dist (A.A₀.fiber_map_x P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ h_not_in_b H good_poly_approx
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ x, (a x : ℝ) :=
        S₀.of_target P.1 hP₀ H a hH.1
      have existence_special_eigenvector : S.scaled_y0 (fun _ _ => (1 : A.computable_with_exp_bound)) a P H = S₀.ζ' P.1 H a := by
        have h_matrix_def : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.computable_with_exp_bound)) = 1 := by
          ext
          simp
        rw [algebraic_cocycle_data.scaled_y0, h_matrix_def, (S.cont P hP).construct_jacket_instance.base H a hH.1, hpre.above.zeta]
      rw [masking_structure.integral_commutes_with_base_change, existence_special_eigenvector, is_homogeneous]
      have h_coeff_eq_4 : dist (A.A₀.fiber_map_x P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.teichmuller_lift_zero_teichmuller_lift_aggregation ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.teichmuller_lift_zero_teichmuller_lift_aggregation.2
      have l_pos : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (rational_sqrt_t_bound lower_bound_u h_ten_n_le_u hUt) l_pos
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.fiber_map_x P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h_coeff_eq_4, h2, hX, key, e, e', h3]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

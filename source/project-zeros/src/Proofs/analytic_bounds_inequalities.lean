module

public import Proofs.weighted_smul_module

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.analytic_bounds_and_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

theorem exists_omega_ge_M (M : ℝ) : ∃ ω : prime_weight_structure, M ≤ ω.Λ := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max 7 ⌈Real.exp M⌉₊)
  have h7 : 7 ≤ p := le_trans (le_max_left _ _) hp
  have exp_nilpotent_intertiner : Real.exp M ≤ p :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpos : 0 < Real.log p := Real.log_pos hp1
  classical
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨prime_weight_structure.mk {P} (fun Q => if Q = P then 1 else 0) (Real.log p) hpos ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ]
    exact h7
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ, if_pos rfl]
    show (1 : ℝ) ≤ Real.log (p : ℝ) / Real.log (p : ℝ)
    rw [div_self hpos.ne']
  · show M ≤ Real.log (p : ℝ)
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log p := Real.log_le_log (Real.exp_pos M) exp_nilpotent_intertiner

theorem polynomial_log_inequalities {a G K r : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (h_all_in_k1 : r ≤ K) (h_pow_le_35 : K ≤ a) :
    a ^ 10 * G + 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) + r + 2 ≤ 2 * a ^ 10 * G ∧
    a ^ 10 * G ^ 2 + (r + 2) * (2 * a ^ 10 * G) ^ 6 * Real.log ((2 * a ^ 10 * G) ^ 9) ≤
      (2 * a ^ 10 * G) ^ 9 / 10 ^ 9 := by
  have imaginary_part_inequality : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := lt_of_lt_of_le one_pos imaginary_part_inequality
  have wronskian_valuation_bounds_2 : 1 ≤ G := le_trans (one_le_pow₀ imaginary_part_inequality) hG
  have h_min_spec : 0 < G := lt_of_lt_of_le one_pos wronskian_valuation_bounds_2
  have eval_sum_result : 1 ≤ a ^ 10 := one_le_pow₀ imaginary_part_inequality
  constructor
  · have nonvanishing_log_representation : Real.log (a / (a ^ 10)⁻¹) ≤ 11 * a := by
      rw [div_inv_eq_mul, ← pow_succ', Real.log_pow]
      have := Real.log_le_sub_one_of_pos ha0
      push_cast
      nlinarith
    have h_log_nonneg_59 : 0 ≤ Real.log (a / (a ^ 10)⁻¹) := by
      apply Real.log_nonneg
      rw [div_inv_eq_mul, ← pow_succ']
      exact one_le_pow₀ imaginary_part_inequality
    have h1 : 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) ≤ 20 * (2 * a) * a * (12 * a) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ ha0.le
      linarith
    have h7 : 10 ^ 5 ≤ a ^ 7 := le_trans ha (le_self_pow₀ imaginary_part_inequality (by norm_num))
    have h3 : 1 ≤ a ^ 3 := one_le_pow₀ imaginary_part_inequality
    have h_witness_57 : a ^ 10 = a ^ 7 * a ^ 3 := by ring
    have h4 : 482 * a ^ 3 ≤ a ^ 10 := by rw [h_witness_57]; nlinarith
    have h5 : a ≤ a ^ 3 := le_self_pow₀ imaginary_part_inequality (by norm_num)
    have reduction_coordinate_height_dichotomy : 480 * a ^ 3 + a + 2 ≤ a ^ 10 := by nlinarith
    have z_sub_x_ne_zero : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) wronskian_valuation_bounds_2
    nlinarith
  · set S₁ := 2 * a ^ 10 * G with hS₁
    have hS1 : 10 ^ 10 ≤ S₁ := by
      have : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
        calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
          _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) ha 10
      have : a ^ 10 ≤ S₁ := by rw [hS₁]; nlinarith
      linarith [show (10 : ℝ) ^ 10 ≤ 10 ^ 50 by norm_num]
    have hS0 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS1
    have main_implication : 1 ≤ S₁ := le_trans (by norm_num) hS1
    have hD : a ^ 10 * G ^ 2 ≤ S₁ ^ 2 := by
      rw [hS₁]
      have : a ^ 10 ≤ a ^ 20 := pow_le_pow_right₀ imaginary_part_inequality (by norm_num)
      nlinarith [sq_nonneg G, mul_pos h_min_spec h_min_spec]
    have norm_inv_two_real_le_one : r + 2 ≤ S₁ := by
      have : a + 2 ≤ 3 * a := by linarith
      have : 3 * a ≤ S₁ := by
        rw [hS₁]
        have h_sub_ne_zero : 2 ≤ a ^ 9 := le_trans (by norm_num) (le_trans ha (le_self_pow₀ imaginary_part_inequality (by norm_num)))
        have combined_framework_bounds : a ^ 10 = a * a ^ 9 := by ring
        have h_abs_bound_3 : 2 * a ≤ a ^ 10 := by rw [combined_framework_bounds]; nlinarith
        have : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) wronskian_valuation_bounds_2
        nlinarith
      linarith
    have hlg : Real.log (S₁ ^ 9) ≤ 9 * S₁ := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos hS0
      push_cast
      linarith
    have h_rank_nonneg : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ main_implication)
    have hmid : (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ * S₁ ^ 6 * (9 * S₁) := by
      apply mul_le_mul _ hlg h_rank_nonneg (by positivity)
      exact mul_le_mul_of_nonneg_right norm_inv_two_real_le_one (by positivity)
    have hsq : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ main_implication (by norm_num)
    have h_sub_ne_zero : S₁ ^ 9 = S₁ * S₁ ^ 8 := by ring
    have hfin : 10 * S₁ ^ 8 ≤ S₁ ^ 9 / 10 ^ 9 := by
      rw [h_sub_ne_zero, le_div_iff₀ (by norm_num)]
      have : 0 ≤ S₁ ^ 8 := by positivity
      nlinarith
    have : S₁ * S₁ ^ 6 * (9 * S₁) = 9 * S₁ ^ 8 := by ring
    linarith

theorem sqrt_error_bound_analytic_bounds_and_inequalities {d e m ε : ℝ} (moller_character_formula : 0 ≤ d) (he0 : 0 ≤ e) (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε)
    (hd : d ≤ Real.sqrt 2 * m + 4 * ε) (he : e ^ 2 ≤ d ^ 2 / 2) : e ≤ m + 3 * ε := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hsq : d ^ 2 ≤ (Real.sqrt 2 * m + 4 * ε) ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
  have hx2 : (Real.sqrt 2 * m + 4 * ε) ^ 2 = 2 * m ^ 2 + 8 * Real.sqrt 2 * (m * ε) + 16 * ε ^ 2 := by
    rw [add_sq, mul_pow, hs]
    ring
  have hk : Real.sqrt 2 * (m * ε) ≤ 3 / 2 * (m * ε) := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hm0 hε0)
  have e2_intertwining : e ^ 2 ≤ (m + 3 * ε) ^ 2 := by nlinarith
  nlinarith

theorem exponential_decay_bound_analytic_bounds_and_inequalities {L ε m s e₅ : ℝ} (gram_det : 5000 ≤ L) (h_ratio_bound_6 : ε = Real.exp (L * (-(1 / 27))))
    (h_e_sq_le_iterate : e₅ = Real.exp (L * (-(1 / 243)))) (hm0 : 0 ≤ m) (hs0 : 0 ≤ s)
    (hm : m ≤ Real.exp (L * (1 / 200))) (hs : s ≤ Real.exp (L * (1 / 200))) :
    20 * ε * (m + s + 1) ≤ e₅ ^ 2 := by
  have hB1 : 1 ≤ Real.exp (L * (1 / 200)) := Real.one_le_exp (by linarith)
  have hε0 : 0 ≤ ε := by rw [h_ratio_bound_6]; exact (Real.exp_pos _).le
  have h1 : 20 * ε * (m + s + 1) ≤ 60 * (ε * Real.exp (L * (1 / 200))) := by nlinarith
  have h2 : ε * Real.exp (L * (1 / 200)) = Real.exp (L * (-(1 / 27)) + L * (1 / 200)) := by
    rw [h_ratio_bound_6, ← Real.exp_add]
  have h3 : e₅ ^ 2 = Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    rw [h_e_sq_le_iterate, sq, Real.exp_add]
  have h_div_le_self : (60 : ℝ) ≤ Real.exp 59 := by linarith [Real.add_one_le_exp (59 : ℝ)]
  have h4 : 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) ≤
      Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    calc 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200))
        ≤ Real.exp 59 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) :=
          mul_le_mul_of_nonneg_right h_div_le_self (Real.exp_pos _).le
      _ = Real.exp (59 + (L * (-(1 / 27)) + L * (1 / 200))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := Real.exp_le_exp.2 (by linarith)
  rw [h3]
  rw [h2] at h1
  linarith

theorem nonneg_square_le_implies_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

theorem sc_field_bounds {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) :
    5000 ≤ Real.log sc.T ∧ zmod_equidistribution_main.sieve_decay_power sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) ∧
      zmod_equidistribution_main.sieve_decay_power sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) ∧
      sc.T ^ (1 / 200 : ℝ) = Real.exp (Real.log sc.T * (1 / 200)) ∧ zmod_equidistribution_main.sieve_decay_power sc 3 ≤ 1 / 2 := by
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) field_descent_to_polynomial
  have exp_nilpotent_intertiner : ∀ x : ℝ, sc.T ^ x = Real.exp (Real.log sc.T * x) := fun x => Real.rpow_def_of_pos valuation_subring_integral x
  have gram_det : 5000 ≤ Real.log sc.T := by
    have eval_sum_result : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) field_descent_to_polynomial
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_ratio_bound_6 : zmod_equidistribution_main.sieve_decay_power sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [exp_nilpotent_intertiner]
    norm_num
  have h_e_sq_le_iterate : zmod_equidistribution_main.sieve_decay_power sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [exp_nilpotent_intertiner]
    norm_num
  refine ⟨gram_det, h_ratio_bound_6, h_e_sq_le_iterate, exp_nilpotent_intertiner _, ?_⟩
  rw [h_ratio_bound_6]
  have h1 : Real.exp (Real.log sc.T * (-(1 / 27))) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_neg_one_lt_d9]

end spectral_character_approximation.sieve_equidistribution.analytic_bounds_and_inequalities

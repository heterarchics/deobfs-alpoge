module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.entropy_sqrt_inequalities
public import Proofs.zmod_lift_independence

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant.probabilistic_independence_bounds

theorem bound_on_w_function (sc : sieve_parameter_context) :
    entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 6 / sc.T ^ 2 := by
  have valuation_subring_integral : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_cd_positive : 0 < sc.T := by linarith
  have he := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
  have g_nonzero_tau := sc.tau_positive_2
  have hτ : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
  have h_ramification_tower : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    rw [div_le_iff₀ h_cd_positive]
    calc sc.e ≤ 1 / sc.T := he1
      _ = 1 / sc.T ^ 2 * sc.T := by field_simp
  have h_tau_le_pow : sc.τ ≤ 1 / sc.T ^ 8 := by
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := hτ
      _ ≤ (1 / sc.T ^ 2) ^ 4 := by gcongr
      _ = 1 / sc.T ^ 8 := by ring
  have t_plus_s1_ne : (sc.T ^ 10)⁻¹ ≤ 1 / sc.T ^ 8 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [pow_pos h_cd_positive 8, pow_le_pow_left₀ (by norm_num) valuation_subring_integral 2]
  set x := 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by positivity
  have h_x_le_shift : x ≤ 4 / sc.T ^ 8 := by rw [hx]; linarith [show 4 / sc.T ^ 8 = 2 * (1 / sc.T ^ 8) + 2 * (1 / sc.T ^ 8) by ring]
  have cast_expansion_eq : 4 / sc.T ^ 8 ≤ 1 / sc.T ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos h_cd_positive 2, pow_le_pow_left₀ (by norm_num) valuation_subring_integral 6, show sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 by ring]
  have hx2 : x ≤ 1 / sc.T ^ 2 := h_x_le_shift.trans cast_expansion_eq
  have h12 : x ≤ 1 / 2 := hx2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hu : x ≤ 2 * (2 / sc.T ^ 2) ^ 4 := by
    refine h_x_le_shift.trans ?_
    rw [show 2 * (2 / sc.T ^ 2) ^ 4 = 32 / sc.T ^ 8 by ring]
    gcongr; norm_num
  have h_prod_ne_zero : x * sc.T ≤ √x := by
    have hs : √x ≤ 1 / sc.T := by
      rw [Real.sqrt_le_left (by positivity)]
      calc x ≤ 1 / sc.T ^ 2 := hx2
        _ = (1 / sc.T) ^ 2 := by ring
    have hsx : √x * √x = x := Real.mul_self_sqrt hx0
    have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, hsx]
      _ ≤ √x * 1 := by
          gcongr
          calc √x * sc.T ≤ 1 / sc.T * sc.T := by gcongr
            _ = 1 := by field_simp
      _ = √x := mul_one _
  have := entropy_linear_bound_under_constraints hx0 (by positivity) h12 hu h_prod_ne_zero
  linarith [show 3 * (2 / sc.T ^ 2) = 6 / sc.T ^ 2 by ring]

theorem exists_root_with_inverse_property (sc : sieve_parameter_context) (hT : zmod_equidistribution_main.sieve_condition sc) :
    ∃ y : ℝ, 0 < y ∧ 51 ≤ y ∧ y ^ 9 = sc.T ∧ sc.T ^ (1 / 1000 : ℝ) ≤ y ∧ zmod_equidistribution_main.sieve_decay_power sc 2 = y⁻¹ := by
  have valuation_subring_integral : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_cd_positive : 0 < sc.T := by linarith
  refine ⟨sc.T ^ (1 / 9 : ℝ), by positivity, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h_sub_ne_zero : (sc.T ^ (1 / 9 : ℝ)) ^ 9 < (51 : ℝ) ^ 9 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_cd_positive.le] at h_sub_ne_zero
    norm_num at h_sub_ne_zero
    have h1 := hT.1
    have h2 : (2334165173090451 : ℝ) < 10 ^ 5000 :=
      lt_of_lt_of_le (by norm_num : (2334165173090451 : ℝ) < 10 ^ 16) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact lt_irrefl _ ((h_sub_ne_zero.trans h2).trans_le h1)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h_cd_positive.le, show (1 / 9 : ℝ) * ((9 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · unfold zmod_equidistribution_main.sieve_decay_power
    rw [show -((1 / 3 : ℝ) ^ 2) = -(1 / 9) by norm_num, Real.rpow_neg h_cd_positive.le]

theorem linear_bound_involving_sqrt_m (sc : sieve_parameter_context) (hT : zmod_equidistribution_main.sieve_condition sc) {n m : ℕ} (hnm : n ≤ m) (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (n : ℝ) * (50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) ≤ zmod_equidistribution_main.sieve_decay_power sc 2 * √(m : ℝ) := by
  obtain ⟨y, hy0, h_root, h_pow_eq_5, integrality_result, h_sum_bound_3⟩ := exists_root_with_inverse_property sc hT
  have valuation_subring_integral : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_cd_positive : 0 < sc.T := by linarith
  have h_sc_lower_bound_2 : (120 : ℝ) ≤ sc.T := by nlinarith [h_root, h_pow_eq_5, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 51) h_root 9]
  have he1 : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
  have hf := bound_on_w_function sc
  have hδ : 50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 51 / sc.T := by
    have h2 : 120 / sc.T ^ 2 ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ (by positivity) h_cd_positive]; nlinarith
    have : 20 * (6 / sc.T ^ 2) = 120 / sc.T ^ 2 := by ring
    have h3 : 50 * (1 / sc.T) + 1 / sc.T = 51 / sc.T := by ring
    nlinarith
  have h_delta_nonneg_3 : 0 ≤ 50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
    have := sc.chain_edge_lengths_positive
    have : 0 ≤ entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have monomial_degree_lt : (m : ℝ) ≤ y := hm.trans integrality_result
  have hsq : 1 ≤ √(m : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hm1
  have key : (m : ℝ) * (51 / sc.T) ≤ y⁻¹ := by
    rw [← h_pow_eq_5]
    have hy1 : (1 : ℝ) ≤ y := by linarith
    calc (m : ℝ) * (51 / y ^ 9) ≤ y * (y / y ^ 9) := by gcongr
      _ = 1 / y ^ 7 := by field_simp
      _ ≤ 1 / y := by
          apply one_div_le_one_div_of_le hy0
          calc y = y ^ 1 := (pow_one y).symm
            _ ≤ y ^ 7 := pow_le_pow_right₀ hy1 (by norm_num)
      _ = y⁻¹ := one_div y
  rw [h_sum_bound_3]
  calc (n : ℝ) * (50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      ≤ (m : ℝ) * (51 / sc.T) := by gcongr
    _ ≤ y⁻¹ := key
    _ = y⁻¹ * 1 := (mul_one _).symm
    _ ≤ y⁻¹ * √(m : ℝ) := by gcongr

theorem entropy_bound_by_G {Pl : Type} [Fintype Pl] [DecidableEq Pl] {β : product_finite_type → Pl → Fin 3} (hβ : Loc β) (sc : sieve_parameter_context)
    (hT : zmod_equidistribution_main.sieve_condition sc) (hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) : H β ≤ sc.G := by
  obtain ⟨y, hy0, h_root, h_pow_eq_5, integrality_result, -⟩ := exists_root_with_inverse_property sc hT
  refine (entropy_upper_bound_log_card hβ).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_witness_37 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hyT : 2 * y ≤ sc.T := by
    rw [← h_pow_eq_5]
    calc 2 * y ≤ y * y := by nlinarith
      _ = y ^ 2 := by ring
      _ ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  calc (Fintype.card Pl : ℝ) * Real.log 3 ≤ y * 2 := by
        gcongr
        · exact hPl.trans integrality_result
    _ ≤ sc.T := by linarith
    _ ≤ sc.G := sc.t_upper_bound

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem large_prime_factor_product_lower_bound (A B : ℤ) : 1 ≤ large_prime_factor_product A B := by
  refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp => ?_)
  have := Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  split_ifs <;> positivity

private theorem discriminant_nat_abs_upper_bound (A B : ℤ) :
    (elliptic_curve_discriminant A B).natAbs ≤ 31 * max_cubic_quadratic A B := by
  have h := Int.natAbs_add_le (4 * A ^ 3) (27 * B ^ 2)
  norm_num [Int.natAbs_mul, Int.natAbs_pow] at h
  have h₁ := le_max_left (A.natAbs ^ 3) (B.natAbs ^ 2)
  have h₂ := le_max_right (A.natAbs ^ 3) (B.natAbs ^ 2)
  rw [elliptic_curve_discriminant, max_cubic_quadratic]
  linarith

private theorem power_neg_one_over_k_lower_bound {T : ℝ} {k : ℕ} (hk : k ≠ 0) (hT : 0 < T)
    (factorial_degree_bound : T ≤ 2 ^ k) : 1 / 2 ≤ T ^ (-(1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  calc (1 : ℝ) / 2 = ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hk',
          Real.rpow_neg_one, one_div]
    _ ≤ T ^ (-(1 : ℝ) / k) :=
        Real.rpow_le_rpow_of_nonpos hT factorial_degree_bound (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Nat.cast_nonneg k))

private theorem diophantine_integer_point_in_box (hfac : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) {X s : ℝ} (hX : 0 ≤ X)
    (hs : 0 < s) {A B : ℤ} (h_main_bound_2 : no_high_power_divisibility A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : elliptic_curve_discriminant A B ≠ 0) (hN : (large_prime_factor_product A B : ℝ) ≤ X)
    (h_family_bound : X / s < large_prime_factor_product A B) (left_kernel_of_one_minus_eps : s ^ 2 < reduced_resultant A B) :
    integer_point_in_box X (X * s / 31) A B := by
  refine ⟨h_main_bound_2, hA, hB, hD, hN, ?_⟩
  have H_product_rule : (large_prime_factor_product A B : ℝ) * reduced_resultant A B = (elliptic_curve_discriminant A B).natAbs := by
    exact_mod_cast (hfac A B hD).1
  have h_log_height_sum : ((elliptic_curve_discriminant A B).natAbs : ℝ) ≤ 31 * max_cubic_quadratic A B := by
    exact_mod_cast discriminant_nat_abs_upper_bound A B
  have hXs : X * s = X / s * s ^ 2 := by field_simp
  have hlt : X * s < (large_prime_factor_product A B : ℝ) * reduced_resultant A B :=
    hXs ▸ mul_lt_mul'' h_family_bound left_kernel_of_one_minus_eps (by positivity) (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem counting_bound_from_factorization : counting_bound_under_hypotheses := by
  intro hfac d_off_diag_zero C₁ C₂ log_height_upper_bound_height_bounds_and_monotonicity h_separation_2 n X T hX hT S hS
  have h_log_height_nonneg_2 : 0 < X := by linarith
  have he : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hax : 0 ≤ (cubic_tower_bound n : ℝ) * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by positivity
  have hC₁ : 0 ≤ (C₁ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) := by
    positivity
  have hC₂ : 0 ≤ (C₂ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by positivity
  by_cases cumulative_implication : T ≤ 4096
  · have hc : 1 / 2 ≤ T ^ (-(1 : ℝ) / 12) := by
      exact_mod_cast power_neg_one_over_k_lower_bound (k := 12) (by norm_num) hT (by norm_num [cumulative_implication])
    have h := h_separation_2 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    nlinarith [mul_le_mul_of_nonneg_left hc hC₂]
  push Not at cumulative_implication
  have hs : (64 : ℝ) < √T := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hs0 : 0 < √T := by linarith
  have h_mul_le_12 : √T ^ (-(1 : ℝ) / 6) = T ^ (-(1 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
    norm_num
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0)
  have h_factorization_support := Finset.card_filter_add_card_filter_not
    (s := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0))
    (fun q : ℤ × ℤ => (large_prime_factor_product q.1 q.2 : ℝ) ≤ X / √T)
  set S₀ := S.filter fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0
  set R := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0)
  set S₁ := R.filter fun q : ℤ × ℤ => (large_prime_factor_product q.1 q.2 : ℝ) ≤ X / √T
  set S₂ := R.filter fun q : ℤ × ℤ => ¬ (large_prime_factor_product q.1 q.2 : ℝ) ≤ X / √T
  have hcard : (S.card : ℝ) = S₀.card + S₁.card + S₂.card := by
    exact_mod_cast (by omega : S.card = S₀.card + S₁.card + S₂.card)
  have h₀ := d_off_diag_zero n X hX S₀ fun q hq => by
    obtain ⟨q_in_set, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q q_in_set).1, hq, (hS q q_in_set).2.1, (hS q q_in_set).2.2.1⟩
  have h₁ : (S₁.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    by_cases hXs : 1 ≤ X / √T
    · calc (S₁.card : ℝ) ≤ C₂ n * (X / √T) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) :=
            h_separation_2 n (X / √T) hXs S₁ fun q hq => by
              obtain ⟨q_ne_zero_x, hq⟩ := Finset.mem_filter.mp hq
              have hq' := hS q (Finset.mem_filter.mp q_ne_zero_x).1
              exact ⟨hq'.1, hq'.2.1, hq⟩
        _ = C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
              √T ^ (-((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))) := by
            rw [Real.rpow_neg hs0.le, Real.div_rpow h_log_height_nonneg_2.le hs0.le, div_eq_mul_inv, mul_assoc]
        _ ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * √T ^ (-(1 : ℝ) / 6) := by
            gcongr
            exacts [by linarith, by linarith]
        _ = _ := by rw [h_mul_le_12]
    · push Not at hXs
      have hempty : S₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ hq => by
        have : (1 : ℝ) ≤ large_prime_factor_product q.1 q.2 := by
          exact_mod_cast large_prime_factor_product_lower_bound q.1 q.2
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h₂ : (S₂.card : ℝ) ≤ 2 * C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    have morphism_evaluation_at_points : 1 ≤ X * √T / 31 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h31 : 1 / 2 ≤ (31 : ℝ) ^ (-(1 : ℝ) / 6) := by
      exact_mod_cast power_neg_one_over_k_lower_bound (k := 6) (by norm_num) (by norm_num) (by norm_num)
    have hXe : X ^ (1 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 6) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add h_log_height_nonneg_2]
      ring_nf
    calc (S₂.card : ℝ) ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X * √T / 31) ^ (-(1 : ℝ) / 6) :=
          log_height_upper_bound_height_bounds_and_monotonicity n X _ hX morphism_evaluation_at_points S₂ fun q hq => by
            obtain ⟨q_ne_zero_x, h_family_bound⟩ := Finset.mem_filter.mp hq
            obtain ⟨q_in_set, hax⟩ := Finset.mem_filter.mp q_ne_zero_x
            obtain ⟨h_main_bound_2, hD, hN, left_kernel_of_one_minus_eps⟩ := hS q q_in_set
            push Not at hax h_family_bound
            exact diophantine_integer_point_in_box hfac h_log_height_nonneg_2.le hs0 h_main_bound_2 hax.1 hax.2 hD hN h_family_bound
              (by rwa [Real.sq_sqrt hT.le])
      _ = C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) /
            31 ^ (-(1 : ℝ) / 6) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow h_log_height_nonneg_2.le hs0.le, h_mul_le_12,
            ← hXe]
          ring
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h31 hC₁]
  rw [hcard]
  nlinarith

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

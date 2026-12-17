module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem positive_weierstrass_curve_modular_arithmetic (A B : ℤ) : 0 < large_prime_factor_product A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem product_of_powers_times_opaque_positive (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    0 < product_of_powers_times_opaque f A B := by
  have := positive_weierstrass_curve_modular_arithmetic A B
  unfold product_of_powers_times_opaque
  positivity

private theorem div_ineq_equiv {d N X : ℝ} (hd : 0 < d) (hN : 0 < N) :
    d ≤ d / N * X ↔ N ≤ X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_le_mul_iff_right₀ hd]

private theorem weighted_indicator_bounded_by_one (hB : coefficient_bounded_property) (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ)
    (A B : ℤ) : |weighted_indicator f X n A B| ≤ 1 := by
  have hs : |(global_sign n A B : ℝ)| ≤ 1 := by exact_mod_cast (hB f n A B).1
  have hi : |indicator_prop (((|elliptic_curve_discriminant A B| : ℤ) : ℝ) ≤ global_weight f n A B * X)| ≤ 1 := by
    unfold indicator_prop; split_ifs <;> simp
  rw [weighted_indicator, abs_mul]
  simpa using mul_le_mul hs hi (abs_nonneg _) zero_le_one

theorem divisor_sum_approximation_chain : divisor_sum_implies_approximation := by
  intro hId coeff_support_bound h_l1_norm_height f X Y hY A B hD
  set M := 36 * (elliptic_curve_discriminant A B).natAbs ^ 3
  set T := M.divisors.filter fun n => ¬ n ≤ ⌊Y⌋₊
  have hM : M ≠ 0 := by simp [M, hD]
  have hd : (0 : ℝ) < ((|elliptic_curve_discriminant A B| : ℤ) : ℝ) := by exact_mod_cast abs_pos.2 hD
  have hN : (0 : ℝ) < product_of_powers_times_opaque f A B := by exact_mod_cast product_of_powers_times_opaque_positive f A B
  have term_hoewre : ∑ n ∈ M.divisors, weighted_indicator f X n A B =
      indicator_prop (no_high_power_divisibility A B ∧ (product_of_powers_times_opaque f A B : ℝ) ≤ X) := by
    refine (hId f A B hD fun v => indicator_prop (((|elliptic_curve_discriminant A B| : ℤ) : ℝ) ≤ v * X)).trans ?_
    rw [div_ineq_equiv hd hN]
    by_cases hR : no_high_power_divisibility A B <;> by_cases hX : (product_of_powers_times_opaque f A B : ℝ) ≤ X <;>
      simp [indicator_prop, hR, hX]
  have h_diag_approx : ∑ n ∈ M.divisors.filter (· ≤ ⌊Y⌋₊), weighted_indicator f X n A B =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, weighted_indicator f X n A B := by
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · obtain ⟨hn, h_sep_2⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hn, h_sep_2⟩
    · obtain ⟨hn1, h_sep_2⟩ := Finset.mem_Icc.1 hn
      have hs : global_sign n A B = 0 := by
        by_contra hs
        exact hn' (Finset.mem_filter.2
          ⟨Nat.mem_divisors.2 ⟨(coeff_support_bound A B hD).1 n hn1 hs, hM⟩, h_sep_2⟩)
      simp [weighted_indicator, hs]
  rw [← term_hoewre, ← h_diag_approx, ← Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ ⌊Y⌋₊),
    add_sub_cancel_left]
  by_cases htail : representability_condition_weierstrass_curve_modular_arithmetic f X Y A B
  ·
    have h1 : indicator_prop (representability_condition_weierstrass_curve_modular_arithmetic f X Y A B) = 1 := by simp [indicator_prop, htail]
    rw [h1, one_mul,
      ← Finset.sum_filter_of_ne (p := fun n => global_sign n A B ≠ 0) fun n _ h hs => h (by
        simp [weighted_indicator, hs])]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun n _ => weighted_indicator_bounded_by_one h_l1_norm_height f X n A B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (T.filter fun n => global_sign n A B ≠ 0).card ≤
        (M.divisors.filter fun n => global_sign n A B ≠ 0).card :=
      Finset.card_le_card fun n hn => by
        simp only [T, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
    exact_mod_cast hcard.trans (coeff_support_bound A B hD).2
  ·
    rw [Finset.sum_eq_zero fun n hn => ?_]
    · simp [indicator_prop, htail]
    obtain ⟨-, h_sep_2⟩ := Finset.mem_filter.1 hn
    have h_strict_witness : Y < n := (Nat.floor_lt (by linarith)).1 (not_le.1 h_sep_2)
    by_cases hs : global_sign n A B = 0
    · simp [weighted_indicator, hs]
    · have hle : ¬ ((|elliptic_curve_discriminant A B| : ℤ) : ℝ) ≤ global_weight f n A B * X := fun h =>
        htail ⟨hD, n, h_strict_witness, hs, h⟩
      simp only [weighted_indicator, indicator_prop, hle, ↓reduceIte, mul_zero]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

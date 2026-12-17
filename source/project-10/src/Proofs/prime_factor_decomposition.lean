module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd Real

private theorem positive_weierstrass_curve_modular_arithmetic (A B : ℤ) : 0 < large_prime_factor_product A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

theorem decomposition_implies_prime_bound_holds : decomposition_implies_prime_bound := by
  intro h_main_bound_2 h_norm_bound_4 f n X Y hX hY A B htail
  obtain ⟨d, A', B', hd, -, -, -, -, h_deriv_continuous, -, hcard⟩ := h_main_bound_2 f X Y hX hY A B htail
  set N := large_prime_factor_product A' B'
  have hN := positive_weierstrass_curve_modular_arithmetic A' B'
  have h_dvd_count : ((d * N : ℕ) : ℝ) ≤ X :=
    calc ((d * N : ℕ) : ℝ) = d * N := by push_cast; rfl
    _ ≤ d ^ 12 * N := by
      gcongr
      exact le_self_pow₀ (by exact_mod_cast hd) (by norm_num)
    _ ≤ X := h_deriv_continuous
  have htwo : (2 : ℝ) ^ (d * N).primeFactors.card ≤ tower_2_pow n * X ^ (1 / ((n : ℝ) + 1)) :=
    (h_norm_bound_4 n (d * N) (Nat.one_le_iff_ne_zero.2 (by positivity))).trans
      (by gcongr)
  calc (3 : ℝ) ^ (large_prime_factor_product A B).primeFactors.card
      ≤ 3 ^ (d * N).primeFactors.card := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ ((2 : ℝ) ^ (d * N).primeFactors.card) ^ 2 := by
      rw [← pow_mul, pow_mul']
      gcongr
      norm_num
    _ ≤ (tower_2_pow n * X ^ (1 / ((n : ℝ) + 1))) ^ 2 := by gcongr
    _ = (tower_2_pow n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [mul_pow, ← rpow_mul_natCast (by linarith)]
      congr 2
      push_cast
      ring

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

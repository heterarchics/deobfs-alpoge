module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem disc_scaled_by_d (d : ℤ) (A B : ℤ) :
    elliptic_curve_discriminant (d ^ 4 * A) (d ^ 6 * B) = d ^ 12 * elliptic_curve_discriminant A B := by
  unfold elliptic_curve_discriminant; ring

private theorem prime_ge5_divides_disc_forward {p : ℕ} {A B : ℤ} (h : correction_exponent_weierstrass_curve_modular_arithmetic p A B ≠ 0) :
    5 ≤ p ∧ (p : ℤ) ∣ elliptic_curve_discriminant A B := by
  unfold correction_exponent_weierstrass_curve_modular_arithmetic at h
  split_ifs at h with h₁ h₂ <;> first | exact absurd rfl h | exact ⟨not_lt.mp h₁, h₂⟩

private theorem prime_ge5_divides_disc_reverse {p : ℕ} {A B : ℤ} (hp : 5 ≤ p)
    (hd : (p : ℤ) ∣ elliptic_curve_discriminant A B) : correction_exponent_weierstrass_curve_modular_arithmetic p A B ≠ 0 := by
  unfold correction_exponent_weierstrass_curve_modular_arithmetic
  split_ifs <;> omega

private theorem prime_factors_card_le_log (hI : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : elliptic_curve_discriminant A' B' ≠ 0) :
    (large_prime_factor_product ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')).primeFactors.card ≤
      (d * large_prime_factor_product A' B').primeFactors.card := by
  have h_eventually_2 : elliptic_curve_discriminant ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [disc_scaled_by_d]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega))) hD
  have hN : large_prime_factor_product A' B' ≠ 0 := by
    intro h
    have := (hI A' B' hD).1
    rw [h, zero_mul] at this
    exact hD (Int.natAbs_eq_zero.mp this.symm)
  apply Finset.card_le_card
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfac : correction_exponent_weierstrass_curve_modular_arithmetic p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [← ((hI _ _ h_eventually_2).2 p hpp).2.2.1]
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨h5, hdvd⟩ := prime_ge5_divides_disc_forward hfac
  rw [disc_scaled_by_d] at hdvd
  refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, mul_ne_zero (by omega) hN⟩
  rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hdvd with h | h
  · exact dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow h)) _
  · refine dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos ?_) _
    rw [((hI A' B' hD).2 p hpp).2.2.1]
    exact prime_ge5_divides_disc_reverse h5 h

theorem main_result_46 : full_decomposition_chain := by
  intro hS hT hI f X Y hX hY A B ⟨hD, n, h_strict_witness, bounded_dep_constant, hle⟩
  obtain ⟨d, A', B', hd, rfl, rfl, h_main_bound_2⟩ := hS A B hD
  have hD' : elliptic_curve_discriminant A' B' ≠ 0 := by
    rw [disc_scaled_by_d] at hD; exact right_ne_zero_of_mul hD
  have hn : 1 ≤ n := by exact_mod_cast (hY.trans_lt h_strict_witness).le
  obtain ⟨hdvd, homogeneous_scaling_identity⟩ := hT f d A' B' hd h_main_bound_2 hD' n hn bounded_dep_constant
  obtain ⟨abs_norm_pos, -⟩ := hI A' B' hD'
  set N := large_prime_factor_product A' B'
  set J := reduced_resultant A' B'
  have left_kernel_of_one_minus_eps : 0 < J := Nat.pos_of_ne_zero fun h => hD' <| Int.natAbs_eq_zero.mp <| by
    rw [← abs_norm_pos, h, mul_zero]
  have habs : ((|elliptic_curve_discriminant ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')| : ℤ) : ℝ) =
      (d : ℝ) ^ 12 * N * J := by
    rw [disc_scaled_by_d, abs_mul, abs_pow, Nat.abs_cast, ← Int.natCast_natAbs, ← abs_norm_pos]
    push_cast; ring
  refine ⟨d, A', B', hd, rfl, rfl, h_main_bound_2, hD', ?_, ?_, prime_factors_card_le_log hI hd hD'⟩
  · have hJX : (d : ℝ) ^ 12 * N * J ≤ X * J := by
      rw [← habs, mul_comm X]
      exact hle.trans (mul_le_mul_of_nonneg_right homogeneous_scaling_identity (by linarith))
    exact le_of_mul_le_mul_right hJX (by exact_mod_cast left_kernel_of_one_minus_eps)
  · have := Nat.le_of_dvd (by positivity) hdvd
    calc Y < n := h_strict_witness
      _ ≤ 36 * (d : ℝ) * (J : ℝ) ^ 3 := by exact_mod_cast this

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

module

public import Proofs.discriminant_volume_counting

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open Real

private theorem prime_squared_divides_discriminant {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ elliptic_curve_discriminant A B) : (p : ℤ) ^ 2 ∣ elliptic_curve_discriminant A B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_p_dvd : (p : ℤ) ^ 2 ∣ A ^ 3 := (pow_dvd_pow _ (by norm_num)).trans (pow_dvd_pow_of_dvd hA 3)
  have h_p_divides_2 : (p : ℤ) ∣ 27 * B ^ 2 := by
    have := dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA (by norm_num : 3 ≠ 0)) 4)
    simpa [elliptic_curve_discriminant] using this
  have hB : (p : ℤ) ∣ B := by
    rcases hpz.dvd_or_dvd h_p_divides_2 with h | h
    · have h_exp_lower_bound : p ∣ 3 ^ 3 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_exp_lower_bound)
      omega
    · exact hpz.dvd_of_dvd_pow h
  exact dvd_add (dvd_mul_of_dvd_right h_p_dvd 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)

private theorem divides_discriminant_natAbs {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) :
    large_prime_factor_product A B ∣ (elliptic_curve_discriminant A B).natAbs := by
  set N := (elliptic_curve_discriminant A B).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr hD
  calc large_prime_factor_product A B ∣ ∏ p ∈ N.primeFactors with 5 ≤ p, p ^ N.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        obtain ⟨⟨hpp, h_prime_contains, -⟩, h5⟩ := Finset.mem_filter.mp hp |>.imp_left Nat.mem_primeFactors.mp
        split_ifs with hA
        · have hsq := Int.natAbs_dvd_natAbs.mpr
            (prime_squared_divides_discriminant hpp h5 hA (Int.ofNat_dvd_left.mpr h_prime_contains))
          rw [Int.natAbs_pow, Int.natAbs_natCast] at hsq
          exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hN).mp hsq)
        · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hN h_prime_contains).ne'
    _ ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = N := Nat.prod_factorization_pow_eq_self hN

private theorem from_discriminant_bound {σ A B : ℤ} {X : ℝ} (hσ : σ = 1 ∨ σ = -1) (hX : 1 ≤ X)
    (h_main_bound_2 : no_high_power_divisibility A B) (hpos : 0 < σ * elliptic_curve_discriminant A B)
    (hle : ((σ * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ X) (hA : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    integer_point_in_box X (X ^ 2) A B := by
  have habs : |elliptic_curve_discriminant A B| = σ * elliptic_curve_discriminant A B := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.mp hpos)
  have hDX : ((|elliptic_curve_discriminant A B| : ℤ) : ℝ) ≤ X := habs ▸ hle
  have x_le_x_sq : X ≤ X ^ 2 := by nlinarith
  have hD0 : elliptic_curve_discriminant A B ≠ 0 := by rintro h; simp [h] at hpos
  push_cast at hA
  have h_poly_coeff_nonneg : A ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, abs_zero] at hA
    nlinarith
  have hB0 : B ≠ 0 := by
    rintro rfl
    have h4 : |elliptic_curve_discriminant A 0| = 4 * |A| ^ 3 := by simp [elliptic_curve_discriminant, abs_mul, abs_pow]
    rw [h4] at hDX
    push_cast at hDX
    nlinarith [pow_nonneg (abs_nonneg (A : ℝ)) 3]
  refine ⟨h_main_bound_2, h_poly_coeff_nonneg, hB0, hD0, ?_, ?_⟩
  · have h1 : large_prime_factor_product A B ≤ (elliptic_curve_discriminant A B).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) (divides_discriminant_natAbs hD0)
    calc (large_prime_factor_product A B : ℝ) ≤ ((elliptic_curve_discriminant A B).natAbs : ℝ) := by exact_mod_cast h1
      _ = ((|elliptic_curve_discriminant A B| : ℤ) : ℝ) := by rw [Nat.cast_natAbs]
      _ ≤ X := hDX
  · calc X ^ 2 ≤ |(A : ℝ)| ^ 3 := hA.le
      _ = ((A.natAbs ^ 3 : ℕ) : ℝ) := by push_cast [Nat.cast_natAbs]; rfl
      _ ≤ max_cubic_quadratic A B := by exact_mod_cast le_max_left _ _

theorem bound_transfer_abc_discriminant_gcd_2 : bound_transfer_abc_discriminant_gcd_3 := by
  intro C hC σ hσ n X hX S hS
  have h_log_height_nonneg_2 : 0 < X := zero_lt_one.trans_le hX
  have hbound := hC n X (X ^ 2) hX (one_le_pow₀ hX) S fun q hq =>
    from_discriminant_bound hσ hX (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2.1 (hS q hq).2.2.2
  calc (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X ^ 2) ^ (-(1 : ℝ) / 6) := hbound
    _ = C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
      rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul h_log_height_nonneg_2.le, ← rpow_add h_log_height_nonneg_2]
      congr 2
      push_cast
      ring

end valuation_height_bounds_4.abc_discriminant_gcd

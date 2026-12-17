module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem p_adic_val_eq_factorization {p : ℕ} (hp : p.Prime) (A B : ℤ) :
    disc_val_at_p p A B = (elliptic_curve_discriminant A B).natAbs.factorization p := by
  rw [disc_val_at_p, padicValInt, Nat.factorization_def _ hp]

private theorem p_pow_dvd_gcd_iff {A B : ℤ} {p : ℕ} (hp : p.Prime) (hD : elliptic_curve_discriminant A B ≠ 0)
    (k : ℕ) : (p : ℤ) ^ k ∣ elliptic_curve_discriminant A B ↔ k ≤ disc_val_at_p p A B := by
  rw [p_adic_val_eq_factorization hp, ← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hD),
    ← Int.natCast_dvd, Nat.cast_pow]

private theorem prime_div_disc_implies_div_b {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ elliptic_curve_discriminant A B) : (p : ℤ) ∣ B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_p_divides_2 : (p : ℤ) ∣ 27 * B ^ 2 := by
    simpa [elliptic_curve_discriminant] using dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)
  rcases hpz.dvd_or_dvd h_p_divides_2 with h | h
  · have h_exp_lower_bound : p ∣ 3 ^ 3 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_exp_lower_bound)
    omega
  · exact hpz.dvd_of_dvd_pow h

private theorem p_adic_val_disc_le {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : elliptic_curve_discriminant A B ≠ 0) : correction_exponent_weierstrass_curve_modular_arithmetic p A B ≤ disc_val_at_p p A B := by
  unfold correction_exponent_weierstrass_curve_modular_arithmetic
  split_ifs with h5 h_dvd_discr hA
  · exact Nat.zero_le _
  · rw [← p_pow_dvd_gcd_iff hp hD]
    have hB := prime_div_disc_implies_div_b hp (not_lt.mp h5) hA h_dvd_discr
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by norm_num)).trans
      (pow_dvd_pow_of_dvd hA 3)) 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)
  · rwa [← p_pow_dvd_gcd_iff hp hD, pow_one]
  · exact Nat.zero_le _

private theorem factorization_disc_at_prime {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : elliptic_curve_discriminant A B ≠ 0) :
    (large_prime_factor_product A B).factorization p = correction_exponent_weierstrass_curve_modular_arithmetic p A B := by
  have hN : (elliptic_curve_discriminant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have house_pow_le_pow_house (q : ℕ) : (if (q : ℤ) ∣ A then q ^ 2 else q) = q ^ (if (q : ℤ) ∣ A then 2 else 1) := by
    split_ifs <;> simp
  have hprime {q : ℕ} (hq : q ∈ (elliptic_curve_discriminant A B).natAbs.primeFactors.filter (5 ≤ ·)) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [large_prime_factor_product, Finset.prod_congr rfl fun q _ => house_pow_le_pow_house q,
    Nat.factorization_prod fun q hq => pow_ne_zero _ (hprime hq).ne_zero, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun q hq => by rw [(hprime hq).factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq']
  simp only [correction_exponent_weierstrass_curve_modular_arithmetic, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hN, not_false_eq_true,
    and_true, Int.natCast_dvd, hp, true_and]
  by_cases h5 : p < 5
  · have h_rank_bound : ¬ 5 ≤ p := by omega
    simp [h5, h_rank_bound]
  · simp [h5, not_lt.mp h5]

private theorem divides_discriminant_natAbs {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) :
    large_prime_factor_product A B ∣ (elliptic_curve_discriminant A B).natAbs := by
  have hN' : large_prime_factor_product A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
      split_ifs <;> positivity
  refine (Nat.factorization_le_iff_dvd hN' (Int.natAbs_ne_zero.mpr hD)).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [factorization_disc_at_prime hp hD, ← p_adic_val_eq_factorization hp]
    exact p_adic_val_disc_le hp hD
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem cube_div_square_iff {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ^ 3 ∣ m ^ 2 ↔ p ^ 2 ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm), hp.pow_dvd_iff_le_factorization hm,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem cube_div_disc_iff_sq_div_b {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) : (p : ℤ) ^ 3 ∣ elliptic_curve_discriminant A B ↔ (p : ℤ) ^ 2 ∣ B := by
  rw [elliptic_curve_discriminant, dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA 3) 4)]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  have hcop : (p ^ 3).Coprime 27 :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega) |>.pow_right 3)
  rw [← Nat.cast_pow, ← Nat.cast_pow, Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_mul,
    Int.natAbs_pow, show Int.natAbs 27 = 27 from rfl, hcop.dvd_mul_left,
    cube_div_square_iff hp (Int.natAbs_ne_zero.mpr hB)]

private theorem good_reduction_iff_val_bound {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hD : elliptic_curve_discriminant A B ≠ 0) : is_special_prime_weierstrass_curve_modular_arithmetic p A B ↔ 1 ≤ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B := by
  have hdvd := p_pow_dvd_gcd_iff hp hD
  have hnot : ¬ p < 5 := by omega
  simp only [is_special_prime_weierstrass_curve_modular_arithmetic, adjusted_exponent_weierstrass_curve_modular_arithmetic, correction_exponent_weierstrass_curve_modular_arithmetic, hnot, false_or, ↓reduceIte]
  by_cases h_dvd_discr : (p : ℤ) ∣ elliptic_curve_discriminant A B
  · have h1 := (hdvd 1).mp (by rwa [pow_one])
    by_cases hA : (p : ℤ) ∣ A
    · have h2 : (p : ℤ) ^ 2 ∣ elliptic_curve_discriminant A B := by
        have := p_adic_val_disc_le hp hD
        simp only [correction_exponent_weierstrass_curve_modular_arithmetic, hnot, h_dvd_discr, hA, ↓reduceIte] at this
        exact (hdvd 2).mpr this
      simp only [h_dvd_discr, hA, ↓reduceIte, h2, true_and, forall_const, ← cube_div_disc_iff_sq_div_b hp h5 hA,
        hdvd]
      omega
    · simp only [h_dvd_discr, hA, ↓reduceIte, IsEmpty.forall_iff, and_true, hdvd]
      omega
  · have h0 : disc_val_at_p p A B = 0 := by
      by_contra h
      have h1 := (hdvd 1).mpr (by omega)
      rw [pow_one] at h1
      exact h_dvd_discr h1
    simp only [h_dvd_discr, ↓reduceIte, h0]
    exact iff_of_false (fun h => h_dvd_discr (dvd_of_mul_right_dvd (by simpa [pow_two] using h.1)))
      (by omega)

theorem discriminant_factorization_main_theorem : discriminant_factorization_property_weierstrass_curve_modular_arithmetic := by
  intro A B hD
  have hdvd := divides_discriminant_natAbs hD
  refine ⟨Nat.mul_div_cancel' hdvd, fun p hp => ⟨?_, Nat.sub_add_cancel
    (p_adic_val_disc_le hp hD), factorization_disc_at_prime hp hD,
    fun h5 => good_reduction_iff_val_bound hp h5 hD⟩⟩
  rw [reduced_resultant, Nat.factorization_div hdvd, Finsupp.tsub_apply,
    factorization_disc_at_prime hp hD, ← p_adic_val_eq_factorization hp, adjusted_exponent_weierstrass_curve_modular_arithmetic]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

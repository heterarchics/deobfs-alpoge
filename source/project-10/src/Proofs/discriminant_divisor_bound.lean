module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem prime_lt_five_is_two_or_three {p : ℕ} (hp : p.Prime) (h : p < 5) :
    p = 2 ∨ p = 3 := by
  interval_cases p <;> first | omega | norm_num at hp

private theorem prime_div_36_lt_five {p : ℕ} (hp : p.Prime) (h : p ∣ 36) : p < 5 := by
  rcases hp.dvd_mul.1 (show p ∣ 2 ^ 2 * 3 ^ 2 by norm_num [h]) with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega

private theorem prime_power_div_36_disc_cubed {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) {p e : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hs : local_sign p e A B ≠ 0) :
    p ^ e ∣ 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 := by
  have := Fact.mk hp
  have hD' : (elliptic_curve_discriminant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have complex_sign_to_zmod2 : p ^ disc_val_at_p p A B ∣ (elliptic_curve_discriminant A B).natAbs := pow_padicValNat_dvd
  have h_j_bound_2 : p < 5 → p ^ 2 ∣ 36 := fun h5 => by
    rcases prime_lt_five_is_two_or_three hp h5 with rfl | rfl <;> norm_num
  unfold local_sign at hs
  by_cases h1 : e = 1
  · subst h1
    have integrality_under_hasse_derivative_property : is_special_prime_weierstrass_curve_modular_arithmetic p A B := by
      by_contra h
      simp [h] at hs
    rw [pow_one]
    rcases integrality_under_hasse_derivative_property with h5 | ⟨h2, -⟩
    · exact ((dvd_pow_self p two_ne_zero).trans (h_j_bound_2 h5)).mul_right _
    · have h_dvd_discr : p ∣ (elliptic_curve_discriminant A B).natAbs :=
        Int.ofNat_dvd_left.1 ((dvd_pow_self _ two_ne_zero).trans h2)
      exact (h_dvd_discr.trans (dvd_pow_self _ three_ne_zero)).mul_left _
  · simp only [he, h1, ↓reduceIte] at hs
    have hc : elliptic_curve_discriminant A B ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A B ∧ not_highly_divisible p A B ∧
        adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 = e := by
      by_contra h
      simp [h] at hs
    obtain ⟨-, integrality_under_hasse_derivative_property, -, hk⟩ := hc
    have hle : e ≤ disc_val_at_p p A B + 2 := by
      rw [← hk, adjusted_exponent_weierstrass_curve_modular_arithmetic]
      omega
    rcases integrality_under_hasse_derivative_property with h5 | ⟨h2, -⟩
    · calc p ^ e ∣ p ^ (2 + disc_val_at_p p A B) := pow_dvd_pow p (by omega)
        _ = p ^ 2 * p ^ disc_val_at_p p A B := pow_add _ _ _
        _ ∣ 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 :=
          mul_dvd_mul (h_j_bound_2 h5) (complex_sign_to_zmod2.trans (dvd_pow_self _ three_ne_zero))
    · have h2' : 2 ≤ disc_val_at_p p A B :=
        (padicValNat_dvd_iff_le hD').1 (Int.ofNat_dvd_left.1 (by exact_mod_cast h2))
      calc p ^ e ∣ p ^ (disc_val_at_p p A B * 3) := pow_dvd_pow p (by omega)
        _ = (p ^ disc_val_at_p p A B) ^ 3 := pow_mul _ _ _
        _ ∣ (elliptic_curve_discriminant A B).natAbs ^ 3 := pow_dvd_pow_of_dvd complex_sign_to_zmod2 3
        _ ∣ 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 := dvd_mul_left _ _

private theorem nat_div_36_disc_cubed {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hs : global_sign n A B ≠ 0) : n ∣ 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 := by
  have hM : 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.2 hD))
  refine (Nat.factorization_prime_le_iff_dvd (by omega) hM).1 fun p hp => ?_
  by_cases he : n.factorization p = 0
  · rw [he]
    exact Nat.zero_le _
  · have hloc := Finsupp.prod_ne_zero_iff.1 hs p (Finsupp.mem_support_iff.2 he)
    exact (hp.pow_dvd_iff_le_factorization hM).1 (prime_power_div_36_disc_cubed hD hp he hloc)

private theorem count_nonzero_exponents_le_three (p K : ℕ) (A B : ℤ) :
    ∑ e ∈ Finset.range (K + 1), (if local_sign p e A B ≠ 0 then 1 else 0) ≤ 3 := by
  calc _ ≤ ∑ e ∈ Finset.range (K + 1), ((if e = 0 then 1 else 0) + (if e = 1 then 1 else 0) +
        (if e = adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 then 1 else 0)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hs : local_sign p e A B = 0
        · simp [hs]
        · have : e = 0 ∨ e = 1 ∨ e = adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 := by
            by_contra h
            simp only [not_or] at h
            exact hs (by simp [local_sign, h.1, h.2.1, Ne.symm h.2.2])
          rcases this with rfl | rfl | rfl <;> simp [hs]
    _ ≤ 1 + 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr <;> (rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)

private theorem card_divisors_bound {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0)
    (hfac : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) (H_product_rule : divisor_sum_euler_product) :
    ((36 * (elliptic_curve_discriminant A B).natAbs ^ 3).divisors.filter fun n => global_sign n A B ≠ 0).card ≤
      9 * 3 ^ (large_prime_factor_product A B).primeFactors.card := by
  set M := 36 * (elliptic_curve_discriminant A B).natAbs ^ 3 with matrix_def_proof
  have hD' : (elliptic_curve_discriminant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD')
  set g : ℕ → ℕ → ℕ := fun p e => if local_sign p e A B ≠ 0 then 1 else 0 with hg
  have hg0 : ∀ p, g p 0 = 1 := fun p => by simp [hg, local_sign]
  have hcard : (M.divisors.filter fun n => global_sign n A B ≠ 0).card =
      ∑ n ∈ M.divisors, n.factorization.prod g := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hs
    · exact (Finset.prod_eq_one fun p hp => by simp [hg, Finsupp.prod_ne_zero_iff.1 hs p hp]).symm
    · obtain ⟨p, hp, hp0⟩ :
          ∃ p ∈ n.factorization.support, local_sign p (n.factorization p) A B = 0 := by
        by_contra h
        push Not at h
        exact hs (Finsupp.prod_ne_zero_iff.2 h)
      exact (Finset.prod_eq_zero hp (by simp [hg, hp0])).symm
  have hsub : M.primeFactors ⊆ insert 2 (insert 3 (large_prime_factor_product A B).primeFactors) := by
    intro p h_mem_filter_snd
    obtain ⟨hp, hpdvd, -⟩ := Nat.mem_primeFactors.1 h_mem_filter_snd
    by_cases h5 : p < 5
    · rcases prime_lt_five_is_two_or_three hp h5 with rfl | rfl <;> simp
    · have h_dvd_discr : p ∣ (elliptic_curve_discriminant A B).natAbs := by
        rcases hp.dvd_mul.1 hpdvd with h_radical_pos | house_pow_le_pow_house
        · exact absurd (prime_div_36_lt_five hp h_radical_pos) h5
        · exact hp.dvd_of_dvd_pow house_pow_le_pow_house
      have h_cong_lift : (large_prime_factor_product A B).factorization p = correction_exponent_weierstrass_curve_modular_arithmetic p A B :=
        ((hfac A B hD).2 p hp).2.2.1
      have hpos : correction_exponent_weierstrass_curve_modular_arithmetic p A B ≠ 0 := by
        simp only [correction_exponent_weierstrass_curve_modular_arithmetic, h5, Int.ofNat_dvd_left.2 h_dvd_discr, ↓reduceIte]
        split_ifs <;> norm_num
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, h_cong_lift]
      exact hpos
  calc (M.divisors.filter fun n => global_sign n A B ≠ 0).card
      = ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e := by
        rw [hcard, H_product_rule ℕ g hg0 M hM]
    _ ≤ 3 ^ M.primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ fun p _ => count_nonzero_exponents_le_three p _ A B
    _ ≤ 3 ^ (2 + (large_prime_factor_product A B).primeFactors.card) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        refine (Finset.card_le_card hsub).trans ?_
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le 3 (large_prime_factor_product A B).primeFactors
        omega
    _ = 9 * 3 ^ (large_prime_factor_product A B).primeFactors.card := by
        rw [pow_add]
        norm_num

theorem main_factorization_implies_divisor_bound : factorization_implies_divisor_bound := fun hfac H_product_rule _ _ hD =>
  ⟨fun _ hn hs => nat_div_36_disc_cubed hD hn hs, card_divisors_bound hD hfac H_product_rule⟩

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

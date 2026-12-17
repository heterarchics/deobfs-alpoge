module
public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem disc_scaled_by_d (d : ℕ) (A B : ℤ) :
    elliptic_curve_discriminant ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = (d : ℤ) ^ 12 * elliptic_curve_discriminant A B := by
  unfold elliptic_curve_discriminant; ring

private theorem prime_power_divisibility_coprime_base {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (k m : ℕ)
    (X : ℤ) : (p : ℤ) ^ k ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ^ k ∣ X := by
  refine ⟨fun h => ?_, fun h => h.mul_left _⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((d : ℤ) ^ m) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow k m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  exact hcop.dvd_of_dvd_mul_left h

private theorem prime_divisibility_coprime_base {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (m : ℕ) (X : ℤ) :
    (p : ℤ) ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ∣ X := by
  simpa using prime_power_divisibility_coprime_base hp hpd 1 m X

private theorem invariant_under_disc_scaling_weierstrass_curve_modular_arithmetic_2 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : elliptic_curve_discriminant A B ≠ 0) :
    disc_val_at_p p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = disc_val_at_p p A B := by
  have := Fact.mk hp
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hpd (dvd_zero p))
  have hnd : ¬ (p : ℤ) ∣ (d : ℤ) ^ 12 := by
    simpa using (prime_divisibility_coprime_base hp hpd 12 1).not.mpr (by exact_mod_cast hp.not_dvd_one)
  rw [disc_val_at_p, disc_val_at_p, disc_scaled_by_d, padicValInt.mul (pow_ne_zero _ hd) hD,
    padicValInt.eq_zero_of_not_dvd hnd, zero_add]

private theorem invariant_under_disc_scaling_weierstrass_curve_modular_arithmetic_3 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : elliptic_curve_discriminant A B ≠ 0) :
    adjusted_exponent_weierstrass_curve_modular_arithmetic p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = adjusted_exponent_weierstrass_curve_modular_arithmetic p A B := by
  simp only [adjusted_exponent_weierstrass_curve_modular_arithmetic, correction_exponent_weierstrass_curve_modular_arithmetic, invariant_under_disc_scaling_weierstrass_curve_modular_arithmetic_2 hp hpd hD, disc_scaled_by_d,
    prime_divisibility_coprime_base hp hpd]

private theorem preserved_under_disc_scaling {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (h : is_special_prime_weierstrass_curve_modular_arithmetic p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B)) : is_special_prime_weierstrass_curve_modular_arithmetic p A B := by
  simpa only [is_special_prime_weierstrass_curve_modular_arithmetic, disc_scaled_by_d, prime_divisibility_coprime_base hp hpd,
    prime_power_divisibility_coprime_base hp hpd] using h

private theorem factorization_of_36dJ3 {d J : ℕ} (hd : d ≠ 0) (left_kernel_of_one_minus_eps : J ≠ 0) (p : ℕ) :
    (36 * d * J ^ 3).factorization p =
      (36 : ℕ).factorization p + d.factorization p + 3 * J.factorization p := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ left_kernel_of_one_minus_eps),
    Nat.factorization_mul (by norm_num) hd, Nat.factorization_pow]
  simp

private theorem nonzero_given_hypothesis (hI : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) :
    reduced_resultant A B ≠ 0 := by
  intro h
  have abs_norm_pos := (hI A B hD).1
  rw [h, mul_zero, eq_comm, Int.natAbs_eq_zero] at abs_norm_pos
  exact hD abs_norm_pos

private theorem nonnegativity_weierstrass_curve_modular_arithmetic (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) :
    0 ≤ local_weight_weierstrass_curve_modular_arithmetic f p e A B := by
  unfold local_weight_weierstrass_curve_modular_arithmetic
  split_ifs <;> positivity

private theorem valuation_height_bounds_7 (hI : discriminant_factorization_property_weierstrass_curve_modular_arithmetic) (f : ℕ → ℤ → ℤ → ℕ) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : elliptic_curve_discriminant A' B' ≠ 0) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hs : local_sign p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0) :
    e ≤ (36 * d * reduced_resultant A' B' ^ 3).factorization p ∧
      local_weight_weierstrass_curve_modular_arithmetic f p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤
        (p : ℝ) ^ (reduced_resultant A' B').factorization p := by
  obtain ⟨h_not_le_2, -, -, h_intro_var_6⟩ := (hI A' B' hD).2 p hp
  have left_kernel_of_one_minus_eps := nonzero_given_hypothesis hI hD
  have hM := factorization_of_36dJ3 (by omega : d ≠ 0) left_kernel_of_one_minus_eps p
  have h_radical_pos : p < 5 → 2 ≤ (36 : ℕ).factorization p := fun h5 => by
    rw [← hp.pow_dvd_iff_le_factorization (by norm_num)]
    interval_cases p <;> first | (norm_num at hp; done) | norm_num
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases Nat.lt_or_ge e 2 with e2_intertwining | e2_intertwining
  · obtain rfl : e = 1 := by omega
    have integrality_under_hasse_derivative_property : is_special_prime_weierstrass_curve_modular_arithmetic p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
      by_contra h
      simp [local_sign, h] at hs
    refine ⟨?_, by simpa [local_weight_weierstrass_curve_modular_arithmetic] using one_le_pow₀ hp1⟩
    by_cases h5 : p < 5
    · have := h_radical_pos h5
      omega
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
      omega
    · have := (h_intro_var_6 (by omega)).mp (preserved_under_disc_scaling hp hpd integrality_under_hasse_derivative_property)
      omega
  · have kernel_nonzero : ¬ (e = 0) ∧ ¬ (e = 1) := by omega
    simp only [local_sign, kernel_nonzero.1, kernel_nonzero.2, ↓reduceIte] at hs
    split_ifs at hs with hc
    · obtain ⟨-, integrality_under_hasse_derivative_property, h_main_bound_2, hidx⟩ := hc
      have hpd : ¬ p ∣ d := by
        rintro ⟨k, rfl⟩
        exact h_main_bound_2 ⟨Dvd.intro (k ^ 4 * A') (by push_cast; ring),
          Dvd.intro (k ^ 6 * B') (by push_cast; ring)⟩
      rw [invariant_under_disc_scaling_weierstrass_curve_modular_arithmetic_3 hp hpd hD, ← h_not_le_2]         at hidx
      refine ⟨?_, ?_⟩
      · by_cases h5 : p < 5
        · have := h_radical_pos h5
          omega
        · have := (h_intro_var_6 (by omega)).mp (preserved_under_disc_scaling hp hpd integrality_under_hasse_derivative_property)
          omega
      · simp only [local_weight_weierstrass_curve_modular_arithmetic, show ¬ e < 2        by omega, ↓reduceIte]
        rw [← hidx, Nat.add_sub_cancel]
        exact div_le_self (by positivity) (one_le_pow₀ hp1)
    · exact absurd rfl hs

private theorem prime_factors_pow_factorization_dvd (n : ℕ) {J : ℕ} (left_kernel_of_one_minus_eps : J ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ J.factorization p ∣ J := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self left_kernel_of_one_minus_eps,
    Finsupp.prod_of_support_subset (s := n.primeFactors ∪ J.factorization.support) _
      Finset.subset_union_right _ fun _ _ => pow_zero _]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem hypothesis_implies_scaled_bound_weierstrass_curve_modular_arithmetic_3 : hypothesis_implies_scaled_bound_weierstrass_curve_modular_arithmetic_2 := by
  intro hI f d A' B' hd _ hD n hn hs
  have left_kernel_of_one_minus_eps := nonzero_given_hypothesis hI hD
  rw [global_sign, Finsupp.prod, Nat.support_factorization, Finset.prod_ne_zero_iff] at hs
  have hloc := fun p (hp : p ∈ n.primeFactors) =>
    valuation_height_bounds_7 hI f hd hD (Nat.prime_of_mem_primeFactors hp)
      (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp)) (hs p hp)
  refine ⟨(Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero _ left_kernel_of_one_minus_eps))).mp ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact (hloc p hp).1
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  · calc global_weight f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')
        = ∏ p ∈ n.primeFactors,
            local_weight_weierstrass_curve_modular_arithmetic f p (n.factorization p) ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
          rw [global_weight, Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (reduced_resultant A' B').factorization p :=
          Finset.prod_le_prod₀ (fun p _ => nonnegativity_weierstrass_curve_modular_arithmetic f _ _ _ _) fun p hp => (hloc p hp).2
      _ ≤ reduced_resultant A' B' := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero left_kernel_of_one_minus_eps) (prime_factors_pow_factorization_dvd n left_kernel_of_one_minus_eps)

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

import Proofs.number_field_counting_bounds_3

section

noncomputable section
open NumberField Module malle_conjecture_number_field_counting

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2.discriminant_real_arithmetic
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds

theorem discriminant_natAbs_bound (dvd : valuation_radical_condition.galois_discriminant_divisibility.discr_divides_m_power) (K : Type) [Field K]
    [NumberField K] (m : ℕ)
    (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    (discr K).natAbs ≤ m ^ (finrank ℚ K ^ 2 + 1) := by
  have hd : (discr K).natAbs ∣ m ^ finrank ℚ K ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr (dvd K m hm h)
    simpa [Int.natAbs_pow] using this
  calc (discr K).natAbs ≤ m ^ finrank ℚ K ^ 2 := Nat.le_of_dvd (pow_pos hm _) hd
    _ ≤ m ^ (finrank ℚ K ^ 2 + 1) := Nat.pow_le_pow_right hm (Nat.le_succ _)

theorem nat_real_cast_arithmetic (n g : ℕ) :
    (((n + 1) * (g + 1) - 1 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * ((g : ℝ) + 1) := by
  have h : 1 ≤ (n + 1) * (g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem real_power_exponent_simplification (m n g : ℕ) :
    ((m ^ (n + 1) : ℕ) : ℝ) ^ (1 / (((n + 1) * (g + 1) - 1 : ℕ) + 1 : ℝ)) =
        (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hg : (g : ℝ) + 1 ≠ 0 := by positivity
  rw [nat_real_cast_arithmetic, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  field_simp

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2.discriminant_real_arithmetic

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds

theorem number_field_ramified_primes_bound : prop_number_field_counting_bounds_2_2 := by
  intro C dvd core d g m hm
  have hmM : m ≤ m ^ (d ^ 2 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) m
  obtain ⟨hfin, hcard⟩ := core d ((d ^ 2 + 1) * (g + 1) - 1) m (m ^ (d ^ 2 + 1)) hm hmM
  have hsub : {K : finite_dim_number_field | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} ⊆
      {K : finite_dim_number_field | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ m ^ (d ^ 2 + 1) ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} := by
    rintro K ⟨hK, hp⟩
    refine ⟨hK, ?_, hp⟩
    have := discriminant_real_arithmetic.discriminant_natAbs_bound dvd K.1 m hm hp
    rwa [hK] at this
  refine ⟨hfin.subset hsub, ?_⟩
  calc (Set.ncard _ : ℝ) ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ C d ((d ^ 2 + 1) * (g + 1) - 1) *
        ((m ^ (d ^ 2 + 1) : ℕ) : ℝ) ^ (1 / (((d ^ 2 + 1) * (g + 1) - 1 : ℕ) + 1 : ℝ)) := hcard
    _ = adjusted_genus_parameter C d g * (m :        ℝ) ^ (1 / (g + 1 : ℝ)) := by
      rw [discriminant_real_arithmetic.real_power_exponent_simplification];         rfl

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2

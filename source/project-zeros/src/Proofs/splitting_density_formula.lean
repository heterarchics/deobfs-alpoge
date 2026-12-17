module

public import Proofs.galois_frobenius_splitting

@[expose] public section

namespace additive_combinatorics_sieve

open NumberField Ideal

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_over_galois_eq_one {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    ∑ c : L ≃ₐ[ℚ] L, arith_frob_density L c p = 1 := by
  have kernel_nonzero_2 := primes_over_nonempty (L := L) hp
  simp only [arith_frob_density, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← primes_over_count_frobenius_sum hp hd,
    div_self (Nat.cast_ne_zero.mpr kernel_nonzero_2)]

theorem galois_sum_multiplicative : valid_smoothing_weights (arith_frob_density L) := by
  refine ⟨fun c p => ?_, fun p => ?_, ?_⟩
  · unfold arith_frob_density
    split_ifs <;> positivity
  · by_cases h : p.Prime ∧ ¬ (p : ℤ) ∣ discr L
    · exact (sum_over_galois_eq_one L h.1 h.2).le
    · simp only [arith_frob_density, h, ↓reduceIte, Finset.sum_const_zero]
      exact zero_le_one
  · refine (Nat.divisors (discr L).natAbs).finite_toSet.subset fun p hp => ?_
    obtain ⟨hpp, hs⟩ := hp
    have hd : (p : ℤ) ∣ discr L := by
      by_contra hd
      exact hs (sum_over_galois_eq_one L hpp hd)
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem splitting_density_formula (K : IntermediateField ℚ L) {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr L) :
    (splitting_count_number_field K p : ℝ) = Module.finrank ℚ L / Nat.card K.fixingSubgroup *
      ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), arith_frob_density L c p := by
  have := prime_span_is_maximal hp
  obtain ⟨⟨P₀, hP₀⟩⟩ : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have hg := primes_over_nonempty (L := L) hp
  have hsum : ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), arith_frob_density L c p =
      (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} := by
    simp only [arith_frob_density, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← frobenius_count_decomposition hp hd (· ∈ K.fixingSubgroup)]
  have h1 : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} : ℝ) *
      P₀.inertiaDeg ℤ = Module.finrank ℚ L := by
    exact_mod_cast primes_over_times_inertia_degree_eq_degree hp hd hP₀
  have h2 : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} : ℝ) * P₀.inertiaDeg ℤ =
      splitting_count_number_field K p * Nat.card K.fixingSubgroup := by
    exact_mod_cast frob_count_times_inertia K hp hd hP₀
  have hH : (Nat.card K.fixingSubgroup : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have := hP₀.1
  have hf : (P₀.inertiaDeg ℤ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.inertiaDeg_pos P₀ ℤ).ne'
  have hg' : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hg
  rw [hsum, ← h1]
  field_simp
  linear_combination -1 * h2

open scoped Classical in
theorem splitting_density_of_prime {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    (splitting_count_number_field L p : ℝ) = if p ∈ totally_split_primes_set L then (Module.finrank ℚ L : ℝ) else 0 := by
  have hg := primes_over_nonempty (L := L) hp
  have h_log_cubed_eq_2 : arith_frob_density L 1 p =
      (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} := by
    simp only [arith_frob_density, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  have hr : splitting_count_number_field L p = Nat.card {P : Ideal (𝓞 L) //
      P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P =>
      ⟨fun h => ⟨prime_norm_p_implies_over_p hp h.1 h.2,
        (arith_frob_iff_abs_norm_eq_p hp (prime_norm_p_implies_over_p hp h.1 h.2)).mpr h.2⟩,
       fun h => ⟨h.1.1, (arith_frob_iff_abs_norm_eq_p hp h.1).mp h.2⟩⟩)
  by_cases hex : ∃ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P
  · obtain ⟨P₀, hP₀, h1⟩ := hex
    have cubic_diophantine_bound_for_helper_fn : ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P := by
      intro P hP
      have := hP.1
      have := hP.2
      have := hP₀.1
      have := hP₀.2
      obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ P (L ≃ₐ[ℚ] L)
      have h2 := h1.conj τ
      rwa [mul_one, mul_inv_cancel, hτ] at h2
    have place_log_norm_eq : Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} =
        Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨fun h => h.1, fun h => ⟨h, cubic_diophantine_bound_for_helper_fn P h⟩⟩)
    have hsplit : p ∈ totally_split_primes_set L :=
      ⟨hp, by rw [h_log_cubed_eq_2, place_log_norm_eq, div_self (Nat.cast_ne_zero.mpr hg)]⟩
    have hf : P₀.inertiaDeg ℤ = 1 :=
      Nat.pow_right_injective hp.two_le (((abs_norm_eq_pow_inertia_degree hP₀).symm.trans
        ((arith_frob_iff_abs_norm_eq_p hp hP₀).mp h1)).trans (pow_one p).symm)
    have hn := primes_over_times_inertia_degree_eq_degree hp hd hP₀
    rw [hf, mul_one] at hn
    simp only [hsplit, ↓reduceIte]
    rw [hr, place_log_norm_eq, hn]
  · have hr0 : Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} = 0 := by
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun P => hex ⟨P.1, P.2.1, P.2.2⟩⟩
    have hns : p ∉ totally_split_primes_set L := fun h => by
      have h2 := h.2
      rw [h_log_cubed_eq_2, hr0, Nat.cast_zero, zero_div] at h2
      exact zero_ne_one h2
    simp only [hns, ↓reduceIte]
    rw [hr, hr0, Nat.cast_zero]

end additive_combinatorics_sieve

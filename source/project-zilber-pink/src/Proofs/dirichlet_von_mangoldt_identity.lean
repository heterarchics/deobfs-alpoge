import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.prime_power_norm_ideal
import Proofs.prime_power_log_sum
import Proofs.dirichlet_char_sum

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem dirichlet_von_mangoldt_identity (n : ℕ) :
    (spectrum_fiber_properties.ideal_power_sum_real K n : ℂ) =
      ∑ χ : DirichletCharacter ℂ N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) +
        (truncated_log_prime_counting_function N K n : ℂ) := by
  classical
  rw [← Finset.sum_mul]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    have from_membership : 1 ≤ k := hk
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [dirichlet_character_sum_at_prime_power (N := N) hp from_membership]
    by_cases h_prime_contains : p ∣ N
    · have key : spectrum_fiber_properties.ideal_power_sum_real K (p ^ k) = truncated_log_prime_counting_function N K (p ^ k) := by
        unfold spectrum_fiber_properties.ideal_power_sum_real truncated_log_prime_counting_function
        refine finsum_congr fun v => Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        by_cases h : Ideal.absNorm v.asIdeal ^ j = p ^ k
        · have h_selector_def := prime_power_norm_membership v hp hj1 h
          have norm_times_unit : (N : 𝓞 K) ∈ v.asIdeal := by
            obtain ⟨m, hm⟩ := h_prime_contains
            rw [hm, Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ h_selector_def
          rw [if_pos h, if_pos ⟨norm_times_unit, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2)]
      rw [if_neg (fun h => h.1 h_prime_contains), zero_mul, zero_add, key]
    · have ht_result : truncated_log_prime_counting_function N K (p ^ k) = 0 := by
        unfold truncated_log_prime_counting_function
        refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        rw [if_neg]
        rintro ⟨norm_times_unit, h⟩
        exact coprime_not_in_ideal v (prime_power_norm_membership v hp hj1 h)
          ((Nat.Prime.coprime_iff_not_dvd hp).2 h_prime_contains) norm_times_unit
      rw [ht_result, prime_power_log_sum_formula (N := N) (K := K) hp h_prime_contains from_membership, hΛ]
      by_cases ho : orderOf (p : ZMod N) ∣ k
      · rw [if_pos ho, if_pos ⟨h_prime_contains, ho⟩]
        push_cast
        ring
      · rw [if_neg ho, if_neg (fun h => ho h.2)]
        push_cast
        ring
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn
    have hK : spectrum_fiber_properties.ideal_power_sum_real K n = 0 := by
      unfold spectrum_fiber_properties.ideal_power_sum_real
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      intro h
      exact hn (h ▸ norm_power_is_prime_power_dedekind_zeta_analytic v hj1)
    have ht_result : truncated_log_prime_counting_function N K n = 0 := by
      unfold truncated_log_prime_counting_function
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hn (h ▸ norm_power_is_prime_power_dedekind_zeta_analytic v hj1)
    rw [hK, ht_result, hΛ]
    simp

end extended_scheme_height_properties

end invariant_function_structure

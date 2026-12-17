import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.prime_power_norm_ideal
import Proofs.height_one_ideal_norm
import Proofs.height_one_spectrum_card

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem prime_power_log_sum_formula {p k : ℕ} (hp : p.Prime) (h_prime_contains : ¬ p ∣ N)
    (hk : 1 ≤ k) :
    spectrum_fiber_properties.ideal_power_sum_real K (p ^ k) =
      if orderOf (p : ZMod N) ∣ k then (N.totient : ℝ) * Real.log p else 0 := by
  classical
  have hcard := height_one_spectrum_card_times_order (K := K) hp h_prime_contains
  set f := orderOf (p : ZMod N) with hf
  have h_sum_bound_12 : 0 < N.totient := Nat.totient_pos.mpr (NeZero.pos N)
  have rational_in_zmultiples_implies_zero : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, mul_zero] at hcard; omega
    · exact h
  have hS : Set.Finite {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal} := by
    apply Set.finite_of_ncard_ne_zero
    intro h0
    rw [h0, zero_mul] at hcard
    omega
  have hinner : ∀ v : HeightOneSpectrum (𝓞 K),
      (∑ j ∈ Finset.Icc 1 (p ^ k), if Ideal.absNorm v.asIdeal ^ j = p ^ k then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
        if (p : 𝓞 K) ∈ v.asIdeal then (if f ∣ k then (f : ℝ) * Real.log p else 0) else 0 := by
    intro v
    by_cases boolean_component_weight : (p : 𝓞 K) ∈ v.asIdeal
    · rw [if_pos boolean_component_weight]
      have hN : Ideal.absNorm v.asIdeal = p ^ f := abs_norm_of_height_one_ideal v hp h_prime_contains boolean_component_weight
      rw [hN]
      have key : ∀ j, (p ^ f) ^ j = p ^ k ↔ f * j = k := fun j => by
        rw [← pow_mul]; exact (Nat.pow_right_injective hp.two_le).eq_iff
      simp_rw [key]
      split_ifs with finrank_pos_5
      · obtain ⟨m, rfl⟩ := finrank_pos_5
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hk; omega
          · exact h
        rw [Finset.sum_eq_single m]
        · rw [if_pos rfl]; push_cast; rw [Real.log_pow]
        · intro j _ hj
          rw [if_neg]
          intro h
          exact hj (Nat.eq_of_mul_eq_mul_left rational_in_zmultiples_implies_zero h)
        · intro hm'
          exfalso
          apply hm'
          rw [Finset.mem_Icc]
          refine ⟨hm, ?_⟩
          calc m ≤ p ^ m := (Nat.lt_pow_self hp.one_lt).le
            _ ≤ p ^ (f * m) := Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left m rational_in_zmultiples_implies_zero)
      · apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h
        exact finrank_pos_5 ⟨j, h.symm⟩
    · rw [if_neg boolean_component_weight]
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro h
      exact boolean_component_weight (prime_power_norm_membership v hp (Finset.mem_Icc.mp hj).1 h)
  rw [spectrum_fiber_properties.ideal_power_sum_real, finsum_congr hinner]
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => if f ∣ k then (f : ℝ) * Real.log p else 0)
      (fun v boolean_component_weight => if_pos (show (p : 𝓞 K) ∈ v.asIdeal from (Set.Finite.mem_toFinset hS).mp boolean_component_weight))]
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS]
    split_ifs with finrank_pos_5
    · rw [← mul_assoc]
      have hc : (({v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard : ℕ) : ℝ) * (f : ℝ) =
          (N.totient : ℝ) := by exact_mod_cast hcard
      rw [hc]
    · simp
  · intro v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact boolean_component_weight (if_neg h)


end extended_scheme_height_properties

end invariant_function_structure

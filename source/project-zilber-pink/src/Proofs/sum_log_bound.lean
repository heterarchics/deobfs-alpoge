import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

theorem sum_log_bound_by_log_N (a N : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then Real.log a else 0) ≤
      Real.log N := by
  have hlt : ∀ k : ℕ, k < a ^ k := fun k => Nat.lt_pow_self (by omega)
  have mixed_sub : ∀ n ∈ Finset.Iic N,
      ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then Real.log a else 0) =
        ∑ k ∈ Finset.Icc 1 N, (if a ^ k = n then Real.log a else 0) := by
    intro n hn
    rw [Finset.mem_Iic] at hn
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k from_membership hk
      rw [Finset.mem_Icc] at hk from_membership
      have kernel_nonzero : ¬ a ^ k = n := by
        intro h
        have h2 := hlt k
        rw [h] at h2
        omega
      simp [kernel_nonzero]
  rw [Finset.sum_congr rfl mixed_sub, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_Iic]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.Icc 1 N).filter (fun k => a ^ k ≤ N) ⊆ Finset.Icc 1 (Nat.log a N) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    exact ⟨hk.1.1, Nat.le_log_of_pow_le (by omega) hk.2⟩
  have hcard : ((Finset.Icc 1 N).filter (fun k => a ^ k ≤ N)).card ≤ Nat.log a N := by
    have := Finset.card_le_card hsub
    simpa using this
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have imaginary_part_inequality : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  calc (((Finset.Icc 1 N).filter (fun k => a ^ k ≤ N)).card : ℝ) * Real.log a
      ≤ (Nat.log a N : ℝ) * Real.log a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg imaginary_part_inequality)
    _ = Real.log ((a : ℝ) ^ Nat.log a N) := by rw [Real.log_pow]
    _ ≤ Real.log N := by
        apply Real.log_le_log (pow_pos ha0 _)
        exact_mod_cast Nat.pow_log_le_self a (by omega)

end

end artin_l_function_frobenius
end invariant_function_structure

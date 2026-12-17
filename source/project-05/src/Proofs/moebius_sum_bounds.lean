module
public import Proofs.squarefree_value_density_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace moebius_sum_bounds

open scoped Classical

theorem moebius_sum_expansion (f : ℤ[X]) (k Y X : ℕ) :
    ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_divisibility_in_range f (d ^ k) X =
      ∑ m ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ),
        (ArithmeticFunction.moebius d : ℝ) := by
  simp only [count_divisibility_in_range, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Nat.cast_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem count_as_indicator_sum (f : ℤ[X]) (k X : ℕ) :
    (count_kfree_evals f k X : ℝ) =
      ∑ m ∈ Finset.Icc 1 X, (if k_free_integer k (f.eval ((m : ℕ) : ℤ)) then 1 else 0 : ℝ) := by
  rw [count_kfree_evals, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp

theorem moebius_sum_bounded_by_squarefree_count (S : Finset ℕ) :
    |∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)| ≤ (S.filter Squarefree).card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with hd
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

theorem moebius_divisor_sum_bounded (k Y : ℕ) (n : ℤ) :
    |∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ n, (ArithmeticFunction.moebius d : ℝ)| ≤ Y := by
  refine (moebius_sum_bounded_by_squarefree_count _).trans ?_
  have h : ((Finset.Icc 1 Y).filter (fun d : ℕ => ((d : ℕ) : ℤ) ^ k ∣ n)).filter Squarefree ⊆ Finset.Icc 1 Y :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have := Finset.card_le_card h
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  exact_mod_cast this

theorem main_inequality_2 (hM : kth_power_radical) (hS : squarefree_kth_power_divisor_count) (k Y : ℕ) (hk : 1 ≤ k) (n : ℤ) :
    |(if k_free_integer k n then 1 else 0 : ℝ) -
        ∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ n, (ArithmeticFunction.moebius d : ℝ)| ≤
      (if n = 0 then (Y : ℝ) else 0) +
        if n ≠ 0 ∧ ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ n then (2 : ℝ) ^ n.natAbs.primeFactors.card
        else 0 := by
  by_cases hn : n = 0
  · subst hn
    have hP : ¬ k_free_integer k 0 := fun h => h.1 rfl
    simpa [hP] using moebius_divisor_sum_bounded k Y 0
  set B := max Y n.natAbs with hB
  set P : ℕ → Prop := fun d => ((d : ℕ) : ℤ) ^ k ∣ n with h_p_def_3
  have term_zudnvw := hM k n B hk hn (le_max_right _ _)
  have h_if_eq : (if k_free_integer k n then 1 else 0 : ℝ) =
      ∑ d ∈ Finset.Icc 1 B with P d, (ArithmeticFunction.moebius d : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) term_zudnvw
    simp only [Int.cast_sum] at this
    calc (if k_free_integer k n then 1 else 0 : ℝ) = ((if k_free_integer k n then 1 else 0 : ℤ) : ℝ) := by
          split_ifs <;> simp
      _ = _ := this.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 B).filter P) (fun d => d ≤ Y)
    (fun d => (ArithmeticFunction.moebius d : ℝ))
  have ideal_restriction_norm_bound : ((Finset.Icc 1 B).filter P).filter (fun d => d ≤ Y) = (Finset.Icc 1 Y).filter P := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, hp⟩, hY⟩
      exact ⟨⟨h1, hY⟩, hp⟩
    · rintro ⟨⟨h1, hY⟩, hp⟩
      exact ⟨⟨⟨h1, hY.trans (le_max_left _ _)⟩, hp⟩, hY⟩
  rw [ideal_restriction_norm_bound] at hsplit
  set T := ((Finset.Icc 1 B).filter P).filter (fun d => ¬ d ≤ Y) with hT
  have hdiff : (if k_free_integer k n then 1 else 0 : ℝ) -
      ∑ d ∈ Finset.Icc 1 Y with P d, (ArithmeticFunction.moebius d : ℝ) =
      ∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ) := by
    rw [h_if_eq, ← hsplit]
    ring
  simp only [h_p_def_3] at hdiff
  rw [hdiff]
  simp only [hn, ite_false, zero_add, ne_eq, not_false_eq_true, true_and]
  have h_primes_iff : ∀ d ∈ T, Y < d ∧ ((d : ℕ) : ℤ) ^ k ∣ n ∧ d ∈ Finset.Icc 1 B := by
    intro d hd
    simp only [hT, Finset.mem_filter, not_le] at hd
    exact ⟨hd.2, hd.1.2, hd.1.1⟩
  by_cases hex : ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ n
  · simp only [hex, ite_true]
    refine (moebius_sum_bounded_by_squarefree_count T).trans ?_
    have hsub : T.filter Squarefree ⊆
        {d ∈ Finset.Icc 1 B | Squarefree d ∧ ((d : ℕ) : ℤ) ^ k ∣ n} := by
      intro d hd
      rw [Finset.mem_filter] at hd ⊢
      obtain ⟨-, log_height_division_bound, hmem⟩ := h_primes_iff d hd.1
      exact ⟨hmem, hd.2, log_height_division_bound⟩
    have h1 := (Finset.card_le_card hsub).trans (hS k n B hk hn)
    exact_mod_cast h1
  · simp only [hex, ite_false]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨hY, log_height_division_bound, -⟩ := h_primes_iff d hd
      have hsq : ¬ Squarefree d := fun hsq => hex ⟨d, hY, hsq, log_height_division_bound⟩
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp [house_zero_eq_zero_house_function_and_theta_polynomials]

theorem root_count_bound_homogeneous (f : ℤ[X]) (hf : f ≠ 0) (X : ℕ) :
    ({m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) = 0}.card) ≤ f.natDegree := by
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  refine Finset.card_le_card_of_injOn (fun m : ℕ => (m : ℤ)) ?_ ?_
  · intro m hm
    obtain ⟨-, hm⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hf).2 hm
  · intro a _ b _ h
    exact Nat.cast_injective h

end moebius_sum_bounds

open moebius_sum_bounds in
theorem counting_error_bound_squarefree_value_density_3_2 (hM : kth_power_radical) (hS : squarefree_kth_power_divisor_count) : moebius_sum_bounds := by
  classical
  intro f k Y X hk hf
  rw [count_as_indicator_sum, moebius_sum_expansion, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun m _ => main_inequality_2 hM hS k Y hk (f.eval ((m : ℕ) : ℤ))).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact_mod_cast root_count_bound_homogeneous f hf X
  · rw [Finset.sum_filter]

end bounded_height_framework.squarefree_value_density_3

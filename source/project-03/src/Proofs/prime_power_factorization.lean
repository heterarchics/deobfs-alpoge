module
public import Proofs.coprime_factorization_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem factorization_of_prime_power_product_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (q : ℕ) :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l).factorization q =
      if P q then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun l hl =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne_zero),
    Finsupp.finset_sum_apply]
  have h : ∀ l ∈ n.primeFactors.filter P,
      (l ^ n.factorization l).factorization q = if l = q then n.factorization l else 0 := by
    intro l hl
    rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).factorization_pow,
      Finsupp.single_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hq : q ∈ n.primeFactors
  · simp [Finset.mem_filter, hq]
  · have h0 : n.factorization q = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
    simp [Finset.mem_filter, hq, h0]

theorem prime_power_product_filter_ne_zero (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l hl =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne_zero

theorem prime_power_product_filter_dvd (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  refine (Nat.factorization_le_iff_dvd (prime_power_product_filter_ne_zero n P) hn).1
    (Finsupp.le_def.2 fun q => ?_)
  rw [factorization_of_prime_power_product_filter]
  split_ifs <;> simp

theorem factorization_coprime_decomposition_diophantine_approximation_bounds_3_3 : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2 := by
  intro a₀ y m ha hy hm hk
  have hA : a₀.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hy
  have hM : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hk' : ∀ l k : ℕ, l.Prime → l ^ k ∣ y.natAbs → l ^ k ∣ m.natAbs → l ^ k ∣ a₀.natAbs := by
    intro l k hl h1 h2
    have h := hk l k hl (by exact_mod_cast Int.ofNat_dvd_left.2 h1)
      (by exact_mod_cast Int.ofNat_dvd_left.2 h2)
    exact Int.ofNat_dvd_left.1 (by exact_mod_cast h)
  have h_finrank_bound_3 : common_divisor_part a₀ y m ∣ y.natAbs := prime_power_product_filter_dvd _ _
  have valuation_compat_3 : common_divisor_part a₀ y m ≠ 0 := prime_power_product_filter_ne_zero _ _
  have h_proportionality : ∀ q, (common_divisor_part a₀ y m).factorization q =
      if q ∣ m.natAbs ∧ y.natAbs.factorization q ≤ a₀.natAbs.factorization q
      then y.natAbs.factorization q else 0 := fun q => factorization_of_prime_power_product_filter _ _ q
  have h1 : coprime_part a₀ y m * common_divisor_part a₀ y m = y.natAbs := Nat.div_mul_cancel h_finrank_bound_3
  have h_bound_42 : coprime_part a₀ y m ≠ 0 := fun h => hY (by rw [← h1, h, zero_mul])
  have hu_prop : ∀ q, (coprime_part a₀ y m).factorization q =
      if q ∣ m.natAbs ∧ y.natAbs.factorization q ≤ a₀.natAbs.factorization q
      then 0 else y.natAbs.factorization q := by
    intro q
    show (y.natAbs / common_divisor_part a₀ y m).factorization q = _
    rw [Nat.factorization_div h_finrank_bound_3, Finsupp.tsub_apply, h_proportionality]
    split_ifs <;> simp
  have h2 : common_divisor_part a₀ y m ∣ a₀.natAbs := by
    refine (Nat.factorization_le_iff_dvd valuation_compat_3 hA).1 (Finsupp.le_def.2 fun q => ?_)
    rw [h_proportionality]
    split_ifs with h
    · exact h.2
    · exact Nat.zero_le _
  have h3 : residual_part a₀ y m ∣ m.natAbs := prime_power_product_filter_dvd _ _
  have hS0 : residual_part a₀ y m ≠ 0 := prime_power_product_filter_ne_zero _ _
  have h_span_eq_germ_submodule : ∀ q, (residual_part a₀ y m).factorization q =
      if ¬ q ∣ coprime_part a₀ y m then m.natAbs.factorization q else 0 :=
    fun q => factorization_of_prime_power_product_filter _ _ q
  have h4 : m.natAbs / residual_part a₀ y m ∣ a₀.natAbs := by
    have hD0 : m.natAbs / residual_part a₀ y m ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h3) (Nat.pos_of_ne_zero hS0)).ne'
    refine (Nat.factorization_le_iff_dvd hD0 hA).1 (Finsupp.le_def.2 fun q => ?_)
    rw [Nat.factorization_div h3, Finsupp.tsub_apply, h_span_eq_germ_submodule]
    by_cases hq : q ∣ coprime_part a₀ y m
    · rw [if_neg (not_not.2 hq), Nat.sub_zero]
      by_cases hp : q.Prime
      · have tail_in_u := (hp.dvd_iff_one_le_factorization h_bound_42).1 hq
        rw [hu_prop] at tail_in_u
        split_ifs at tail_in_u with hP
        · omega
        · by_cases q_in_span_2 : q ∣ m.natAbs
          · have hlt : ¬ y.natAbs.factorization q ≤ a₀.natAbs.factorization q :=
              fun h => hP ⟨q_in_span_2, h⟩
            have hd := hk' q (min (y.natAbs.factorization q) (m.natAbs.factorization q)) hp
              ((hp.pow_dvd_iff_le_factorization hY).2 (min_le_left _ _))
              ((hp.pow_dvd_iff_le_factorization hM).2 (min_le_right _ _))
            have hle := (hp.pow_dvd_iff_le_factorization hA).1 hd
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd q_in_span_2]
            exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    · rw [if_pos hq]
      simp
  have h5 : Nat.Coprime (residual_part a₀ y m) (coprime_part a₀ y m) := by
    refine Nat.coprime_of_dvd fun q hq q_in_set tail_in_u => ?_
    have h := (hq.dvd_iff_one_le_factorization hS0).1 q_in_set
    rw [h_span_eq_germ_submodule] at h
    rw [if_neg (not_not.2 tail_in_u)] at h
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

end bounded_height_framework.diophantine_approximation_bounds_2

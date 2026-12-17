import Proofs.eigenvalue_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem order_di_from_ramification_decomposition : order_dichotomy_from_decomposition := by
  intro hA hF hO L K _ _ _ _ X E φ e ζ d s hp P hE hP
  have hφ : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hp.pos, hp.pow⟩
  have pr := ((hA L K X).2.2 φ φ).2.2.2.2.2.1 hφ
  have fx := fun Q h => (hF L K φ hφ Q h).2 P hP
  obtain ⟨h, R, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := hO L K X E φ e ζ d s hp
  have p1 : galois_action_period φ P = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.2 hP
  have dg := hp.deg
  have d0 := hp.upper_range_set_is_closed
  generalize orderOf φ = n at *
  refine (le_or_gt n d).imp_right fun hn => ?_
  obtain ⟨A, B, a1, exponential_size_bound, s1, s2⟩ : ∃ A B : Finset (valuation_subring_data_reduced_basis_valuation L K), (∀ Q ∈ A, E Q = 1) ∧ (∀ Q ∈ B, P ≠ Q ∧ galois_action_period φ Q < n) ∧
      (d : ℤ) = n * (2 * h - 1 + A.card) + ∑ Q ∈ B, ((n : ℤ) - galois_action_period φ Q) ∧ s = ∑ Q ∈ A, galois_action_period φ Q + 1 := by
    have z : ∀ Q ∈ R.filter fun Q => ¬E Q = 1, E Q = 0 := fun Q h => (hp.red Q).resolve_right (mem_filter.1 h).2
    have o : ∀ Q ∈ (R.filter fun Q => E Q = 1).erase P, E Q = 1 := fun Q h => (mem_filter.1 (mem_of_mem_erase h)).2
    rw [← sum_filter_add_sum_filter_not R fun Q => E Q = 1, ← sum_erase_add _ _ (mem_filter.2 ⟨zmod4_eval_ring_hom P hE hP, hE⟩),
      hE, p1, sum_congr rfl fun Q h => by rw [o Q h], sum_congr (s₁ := R.filter _) rfl fun Q h => by rw [z Q h]]
      at r1 r2
    refine ⟨_, R.filter fun Q => ¬E Q = 1, o, fun Q h => ⟨fun e => (mem_filter.1 h).2 (e ▸ hE),
      (real_inequality_convexity Q (mem_filter.1 h).1).resolve_left (mem_filter.1 h).2⟩, r1.trans ?_, by zify; simpa using r2⟩
    simp only [sub_self, zero_mul, sub_zero, one_mul, sum_const, nsmul_eq_mul]
    ring
  have pair_to_index : ∀ Q ∈ B, 2 * galois_action_period φ Q = n ∨ 3 * galois_action_period φ Q ≤ n := fun Q hQ => by
    obtain ⟨c, hc⟩ := (pr Q).2
    have := (exponential_size_bound Q hQ).2
    rcases (by omega : c ≤ 1 ∨ c = 2 ∨ 3 ≤ c) with h | rfl | h
    · have := Nat.mul_le_mul_left (galois_action_period φ Q) h
      omega
    · omega
    · have := Nat.mul_le_mul_left (galois_action_period φ Q) h
      omega
  have nn : ∀ Q ∈ B, (0 : ℤ) ≤ n - galois_action_period φ Q := fun Q hQ => by have := (exponential_size_bound Q hQ).2; omega
  have two : 1 < B.card → ∃ Q ∈ B, ∃ Q' ∈ B, (n : ℤ) - galois_action_period φ Q + (n - galois_action_period φ Q') ≤ ∑ Q ∈ B, ((n : ℤ) - galois_action_period φ Q) :=
    fun h => have ⟨Q, a, Q', b, c⟩ := one_lt_card.1 h; ⟨Q, a, Q', b, add_le_sum nn a b c⟩
  have t0 := sum_nonneg nn
  have hc : 2 * (h : ℤ) - 1 + A.card ≤ 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ _ from not_le.1 hc) (Int.natCast_nonneg n)
    omega
  obtain rfl : h = 0 := by omega
  rcases (by omega : A.card = 1 ∨ A.card = 0) with h | h <;> rw [h] at s1 <;>
    rcases (by omega : B.card = 0 ∨ B.card = 1 ∨ 1 < B.card) with k | k | k
  · rw [card_eq_zero.1 k, sum_empty] at s1
    omega
  · obtain ⟨Q, rfl⟩ := card_eq_one.1 h
    obtain ⟨Q', rfl⟩ := card_eq_one.1 k
    rw [sum_singleton] at s1 s2
    exact .inl ⟨_, (pr Q').2, by omega, Q, a1 Q (mem_singleton_self Q), s2⟩
  · obtain ⟨Q, a, Q', b, c⟩ := two k
    have := pair_to_index Q a
    have := pair_to_index Q' b
    omega
  · rw [card_eq_zero.1 k, sum_empty] at s1
    omega
  · obtain ⟨Q', rfl⟩ := card_eq_one.1 k
    rw [sum_singleton] at s1
    omega
  · obtain ⟨Q, a, Q', b, c⟩ := two k
    rw [card_eq_zero.1 h, sum_empty] at s2
    have := pair_to_index Q a
    have := pair_to_index Q' b
    have := fx Q (exponential_size_bound Q a).2 (exponential_size_bound Q a).1
    have := fx Q' (exponential_size_bound Q' b).2 (exponential_size_bound Q' b).1
    exact .inr (by omega)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

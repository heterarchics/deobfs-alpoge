module
public import Proofs.elliptic_curve_height_2

namespace valuation_height_bounds_4

private lemma reduce_by_prime_powers_decreases_nat_abs_sum {A B A' B' : ℤ} {p : ℕ} (hp : p.Prime)
    (hA : A = (p : ℤ) ^ 4 * A') (hB : B = (p : ℤ) ^ 6 * B') (h : A ≠ 0 ∨ B ≠ 0) :
    A'.natAbs + B'.natAbs < A.natAbs + B.natAbs := by
  have h2 := hp.two_le
  have h4 : 2 ≤ p ^ 4 := le_trans h2 (Nat.le_self_pow (by norm_num) p)
  have reduction_coordinate_height_dichotomy : 2 ≤ p ^ 6 := le_trans h2 (Nat.le_self_pow (by norm_num) p)
  have eA : A.natAbs = p ^ 4 * A'.natAbs := by
    rw [hA, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have eB : B.natAbs = p ^ 6 * B'.natAbs := by
    rw [hB, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hpos : 0 < A'.natAbs + B'.natAbs := by
    rcases h with h | h
    · have : A' ≠ 0 := by rintro rfl; exact h (by rw [hA, mul_zero])
      have := Int.natAbs_pos.2 this
      omega
    · have : B' ≠ 0 := by rintro rfl; exact h (by rw [hB, mul_zero])
      have := Int.natAbs_pos.2 this
      omega
  have ha := Nat.mul_le_mul_right A'.natAbs h4
  have hb := Nat.mul_le_mul_right B'.natAbs reduction_coordinate_height_dichotomy
  rw [eA, eB]
  linarith

private lemma exists_fourth_sixth_power_factorization (n : ℕ) : ∀ A B : ℤ,
    A.natAbs + B.natAbs = n → (A ≠ 0 ∨ B ≠ 0) →
      ∃ A' B' u : ℤ, u ≠ 0 ∧ no_high_power_divisibility A' B' ∧ A = u ^ 4 * A' ∧ B = u ^ 6 * B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn h0
  by_cases h_main_bound_2 : no_high_power_divisibility A B
  · exact ⟨A, B, 1, one_ne_zero, h_main_bound_2, by ring, by ring⟩
  · unfold no_high_power_divisibility at h_main_bound_2
    push Not at h_main_bound_2
    obtain ⟨p, hp, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := h_main_bound_2
    have h1 : A₁ ≠ 0 ∨ B₁ ≠ 0 := by
      rcases h0 with h | h
      · exact Or.inl (by rintro rfl; exact h (by rw [hA₁, mul_zero]))
      · exact Or.inr (by rintro rfl; exact h (by rw [hB₁, mul_zero]))
    have hlt := reduce_by_prime_powers_decreases_nat_abs_sum hp hA₁ hB₁ h0
    obtain ⟨A', B', u, hu, hr, rfl, rfl⟩ := ih _ (hn ▸ hlt) A₁ B₁ rfl h1
    refine ⟨A', B', p * u, mul_ne_zero (by exact_mod_cast hp.ne_zero) hu, hr, ?_, ?_⟩
    · rw [hA₁]; ring
    · rw [hB₁]; ring

public theorem minimal_form_existence : exists_minimal_form := by
  intro A B hD
  refine exists_fourth_sixth_power_factorization _ A B rfl ?_
  by_contra h
  push Not at h
  obtain ⟨rfl, rfl⟩ := h
  exact hD (by simp [elliptic_curve_discriminant])

end valuation_height_bounds_4

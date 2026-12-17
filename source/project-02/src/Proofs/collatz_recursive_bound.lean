import Proofs.schwarz_lemma_p_adic_core

namespace bounded_height_framework.hilbert_nullstellensatz_core

theorem collatz_base_case (M : ℕ) : recursive_bound 0 M = 0 := rfl

theorem collatz_recursive_step (l M : ℕ) : recursive_bound (l + 1) M = 2 * M + recursive_bound l (8 * (2 * M + 1) ^ 2) := rfl

theorem collatz_monotone_in_M : ∀ (l M M' : ℕ), M ≤ M' → recursive_bound l M ≤ recursive_bound l M'
  | 0, M, M', _ => by simp [collatz_base_case]
  | l + 1, M, M', h => by
    rw [collatz_recursive_step, collatz_recursive_step]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := collatz_monotone_in_M l _ _ h1
    omega

theorem collatz_monotone_in_l (l M : ℕ) : recursive_bound l M ≤ recursive_bound (l + 1) M := by
  rw [collatz_recursive_step]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := collatz_monotone_in_M l _ _ h1
  omega

theorem collatz_monotone_l_general (M l l' : ℕ) (h : l ≤ l') : recursive_bound l M ≤ recursive_bound l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (collatz_monotone_in_l _ M)

theorem pow_add_le_pow_add (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_le_pow_add a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]

theorem cubic_bound_inequality_hilbert_nullstellensatz_core (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]

theorem iterated_cubic_bound : ∀ (l M : ℕ), recursive_bound l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [collatz_base_case]
  | l + 1, M => by
    rw [collatz_recursive_step]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := iterated_cubic_bound l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      pow_add_le_pow_add _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact cubic_bound_inequality_hilbert_nullstellensatz_core M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega

theorem fiber_nonempty_under_nonvanishing : monotone_bounded_growth_condition := by
  refine ⟨fun l l' M M' hl hM => ?_, iterated_cubic_bound⟩
  exact le_trans (collatz_monotone_in_M l M M' hM) (collatz_monotone_l_general M' l l' hl)

end bounded_height_framework.hilbert_nullstellensatz_core

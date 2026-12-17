module
public import Mathlib

@[expose] public section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem choose_mod_pJ_invariant (m : ℤ) {J n : ℕ} (hn : n < p ^ J) :
    ((Ring.choose (m + (p ^ J : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  rw [Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum,
    Finset.sum_eq_single_of_mem (n, 0) (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n))]
  · simp
  rintro ⟨a, b⟩ hab kernel_nonzero
  have hab' : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
  have hb : b ≠ 0 := by rintro rfl; exact kernel_nonzero (by simp_all)
  obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_pow (n := J) (Fact.out : p.Prime) hb (by omega)
  rw [Int.cast_mul, Ring.choose_natCast, hc]
  simp

theorem ring_choose_periodic_mod_pJ (m : ℤ) {J n : ℕ} (hn : n < p ^ J) (k : ℕ) :
    ((Ring.choose (m + (p ^ J * k : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, choose_mod_pJ_invariant K p _ hn, ih]

theorem choose_pj_mul_div (m j i : ℕ) :
    ((m.choose (p ^ j * i) : ℕ) : K) = ((m / p ^ j).choose i : ℕ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [(CharP.natCast_eq_natCast K p).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat,
      pow_succ', mul_assoc, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos, ih, Nat.div_div_eq_div_mul]

theorem choose_pj_mul_div_int (m : ℤ) (j i : ℕ) :
    ((Ring.choose m (p ^ j * i) : ℤ) : K) = ((Ring.choose (m / (p ^ j : ℕ)) i : ℤ) : K) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hi : i < p ^ i := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hn : p ^ j * i < p ^ (j + i) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hi (pow_pos hp j)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -m ≤ k := ⟨(-m).toNat, Int.self_le_toNat _⟩
  rw [← ring_choose_periodic_mod_pJ K p m hn k, ← ring_choose_periodic_mod_pJ K p (m / (p ^ j : ℕ)) hi k]
  have eval_homogeneous_division_equivalence : m / ((p ^ j : ℕ) : ℤ) + ((p ^ i * k : ℕ) : ℤ)
      = (m + ((p ^ (j + i) * k : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) := by
    rw [pow_add, mul_assoc, Nat.cast_mul (p ^ j),
      Int.add_mul_ediv_left _ _ (by exact_mod_cast (pow_pos hp j).ne')]
  have h0 : 0 ≤ m + ((p ^ (j + i) * k : ℕ) : ℤ) := by
    have : k ≤ p ^ (j + i) * k := Nat.le_mul_of_pos_left k (pow_pos hp _)
    omega
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
  rw [eval_homogeneous_division_equivalence, hN, ← Int.natCast_div, Ring.choose_natCast, Ring.choose_natCast]
  simpa using choose_pj_mul_div K p N j i

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights

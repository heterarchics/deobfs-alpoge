module
public import Proofs.nonarchimedean_height_roots
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

namespace factorial_valuation_bounds

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem factorial_positive_in_L (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem factorial_antitone_when_bounded (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (h_half_dim : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial h_half_dim
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem factorial_lower_bound_unbounded_factorial_valuation_bounds_3_2 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem factorial_lower_bound_unbounded_factorial_valuation_bounds_3_3 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (factorial_lower_bound_unbounded_factorial_valuation_bounds_3_2 w h k.succ_pos) ih

end factorial_valuation_bounds

open factorial_valuation_bounds in
theorem factorial_valuation_monotone_holds : factorial_valuation_bounds := by
  intro L _ _ w m d h_half_dim
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (factorial_positive_in_L w d) (factorial_antitone_when_bounded w h h_half_dim))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (factorial_lower_bound_unbounded_factorial_valuation_bounds_3_3 w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (factorial_lower_bound_unbounded_factorial_valuation_bounds_3_3 w h d))]

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

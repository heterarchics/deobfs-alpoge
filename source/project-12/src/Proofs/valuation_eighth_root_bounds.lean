import Proofs.valuation_cover_bounds

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem nat_valuation_bound (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem eighth_root_close_to_one {y : F} (h2 : v 2 < 1) (hy : v y ≤ 1) (z_sub_x_ne_zero : v (y ^ 8 - 1) < 1) : v (y - 1) < 1 := by
  have hQ : v (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y - (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) ≤ 1 := by
    have hp : ∀ (n k : ℕ), v ((n : F) * y ^ k) ≤ 1 := fun n k => by
      rw [map_mul, map_pow]; exact mul_le_one' (nat_valuation_bound v n) (pow_le_one₀ zero_le' hy)
    have e1 : (4 : F) * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y =
        ((4 : ℕ) : F) * y ^ 7 + ((28 : ℕ) : F) * y ^ 5 + ((28 : ℕ) : F) * y ^ 3 + ((4 : ℕ) : F) * y ^ 1 := by
      push_cast; ring
    have e2 : (14 : F) * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1 =
        ((14 : ℕ) : F) * y ^ 6 + ((35 : ℕ) : F) * y ^ 4 + ((14 : ℕ) : F) * y ^ 2 + ((1 : ℕ) : F) * y ^ 0 := by
      push_cast; ring
    rw [e1, e2]
    refine (v.map_sub _ _).trans (max_le ?_ ?_) <;>
      exact (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ((v.map_add _ _).trans
        (max_le (hp _ _) (hp _ _))) (hp _ _))) (hp _ _))
  have e : (y - 1) ^ 8 = (y ^ 8 - 1) - 2 * (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y -
      (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) := by ring
  have h : v ((y - 1) ^ 8) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt z_sub_x_ne_zero ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hQ) h2
  have := valuation_eighth_power_implies_lt v (M := 1) (by simpa using h)
  exact this

theorem ratio_close_to_one_from_eighth_powers {a : Fin 4 → F} (h2 : v 2 < 1) (kernel_nonzero_3 : ∀ i, a i ≠ 0)
    (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (cubic_diophantine_bound_for_helper_fn : ∀ i, v (a i) = norm_sup v a)
    (hbe : v (a 0 ^ 8 - a 1 ^ 8) < norm_sup v a ^ 8) :
    v (a 2 / a 3 - 1) < 1 ∧ v (a 0 / a 3 - a 1 / a 3) < 1 := by
  have h3 : v (a 3) ≠ 0 := (Valuation.ne_zero_iff v).2 (kernel_nonzero_3 3)
  have h1 : v (a 1) ≠ 0 := (Valuation.ne_zero_iff v).2 (kernel_nonzero_3 1)
  have hn : norm_sup v a ≠ 0 := cubic_diophantine_bound_for_helper_fn 3 ▸ h3
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  constructor
  · apply eighth_root_close_to_one v h2
    · rw [map_div₀, cubic_diophantine_bound_for_helper_fn 2, cubic_diophantine_bound_for_helper_fn 3, div_self hn]
    · have : (a 2 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 3 ^ 8 := by
        rw [← e2]; field_simp [kernel_nonzero_3 3]
      rw [this, map_div₀, map_pow, cubic_diophantine_bound_for_helper_fn 3]
      exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
  · have hr : v (a 0 / a 1 - 1) < 1 := by
      apply eighth_root_close_to_one v h2
      · rw [map_div₀, cubic_diophantine_bound_for_helper_fn 0, cubic_diophantine_bound_for_helper_fn 1, div_self hn]
      · have : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp [kernel_nonzero_3 1]
        rw [this, map_div₀, map_pow, cubic_diophantine_bound_for_helper_fn 1]
        exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
    have : a 0 / a 3 - a 1 / a 3 = (a 0 / a 1 - 1) * (a 1 / a 3) := by field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
    rw [this, map_mul, map_div₀ v (a 1), cubic_diophantine_bound_for_helper_fn 1, cubic_diophantine_bound_for_helper_fn 3, div_self hn, mul_one]
    exact hr

end
end bounded_height_framework.valuation_derivation_core

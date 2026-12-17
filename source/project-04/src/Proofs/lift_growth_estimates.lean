module
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.distance_completeness.frames_log_sum_bounds
open bounded_height_framework.V.algebraic_independence_bounding

variable {G G' : ℕ → ℕ}

private theorem factorial_iterate_lower_bound (h : good_function_structure_probabilistic_independence_bounds G) (g d : ℕ) : 2 * d * g.factorial ≤ G^[2] (g + d) := by
  have h₁ : d + d ≤ G^[1] (g + d) := h.c_plus_8_le_C (i := 0) (by change d ≤ g + d; omega) (by change d ≤ g + d; omega)
  exact h.entropy_subadditive (i := 1) (by omega) (h.factorial_le_iterate_succ_iterate_growth_coefficient (i := 0) (by change g ≤ g + d; omega))

private theorem log_factorial_inequality (a d g n : ℕ) (hn : a + 2 * d * g.factorial ≤ n) :
    (a : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ n := by
  have nonvanishing_log_representation : Real.log (g.factorial : ℝ) ≤ g.factorial := Real.log_le_self (by positivity)
  have hn' : ((a + 2 * d * g.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation hd]

theorem lift_bound_with_log_factorial (hL : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + d) ∧ G (g + 1) ≤ G^[2] (g + d) ∧ d ≤ G^[2] (g + d) ∧
      G^[7] (g + 1) ≤ G' (g + d) ∧ G (G^[2] (g + d)) ≤ G' (g + d) ∧
      (G (G^[2] (g + d)) : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + d) := h.1 (by omega)
  have hgd := h.le_iterate_self 1 (g + d)
  have h₂ := h.le_iterate_self 2 (g + d)
  have h₃ : G (G^[2] (g + d)) ≤ G^[3] (g + d) := h.iterate_bound_apply_g le_rfl
  refine ⟨h.two_pow_q_le_C hG (by omega), h.up hG (by norm_num), by omega,
    hL.le (h.lift_iterate_monotone le_rfl (by omega)) (by norm_num), hL.le h₃ (by norm_num), ?_⟩
  refine log_factorial_inequality _ _ _ _ (hL.le (i := 4) (h.c_plus_8_le_C (h.up h₃ le_rfl) ?_) (by norm_num))
  exact h.up (factorial_iterate_lower_bound h g d) (by norm_num)

theorem lift_growth_estimates_d1 (hL : Lift G G') (g d : ℕ) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + 1) ∧ G (g + 1) ≤ G^[2] (g + 1) ∧ G^[7] (g + 1) ≤ G' g ∧
      G (G^[2] (g + 1)) ≤ G' g ∧
      2 * d * Real.log (g.factorial : ℝ) + G (G^[2] (g + 1) + d) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + 1) := le_rfl
  have h₁ := h.le_iterate_self 1 (g + 1)
  have hg : g + 1 ≤ G^[1] g := h.lower_tail_sup g
  have h₂ : G^[2] (g + 1) ≤ G^[3] g := h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 2 hg
  have h₂' : G^[2] (g + 1) ≤ G^[3] (g + d) := h₂.trans (h.lift_iterate_monotone le_rfl (by omega))
  have hd : d ≤ G^[3] (g + d) := by have := h.le_iterate_self 3 (g + d); omega
  have h₅ : G (G^[2] (g + 1) + d) ≤ G^[5] (g + d) := h.iterate_bound_apply_g (h.c_plus_8_le_C h₂' hd)
  refine ⟨h.two_pow_q_le_C hG h₁, h.up hG (by norm_num), hL.le (h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 7 hg) (by norm_num),
    hL.le (h.iterate_bound_apply_g h₂) (by norm_num), ?_⟩
  rw [add_comm]
  refine log_factorial_inequality _ _ _ _ (hL.le (i := 6) (h.c_plus_8_le_C h₅ ?_) (by norm_num))
  exact h.up (factorial_iterate_lower_bound h g d) (by norm_num)

end bounded_height_framework.distance_completeness.frames_log_sum_bounds

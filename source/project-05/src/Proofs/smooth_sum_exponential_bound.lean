module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open Real

theorem main_theorem_2 : smooth_sum_bound_implies_exponential_bound := by
  rintro ⟨ε, K, -, hK⟩
  refine ⟨log (max K 1) + (1 + ε) * log 4, fun a b y ha hb hab hy => ?_⟩
  have hp := Nat.minFac_prime (n := a + b) (by omega)
  have hy1 : (1 : ℝ) ≤ y := by
    have := hy _ hp (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
    exact_mod_cast hp.one_lt.le.trans this
  have nonvanishing_log_representation : 0 ≤ log (max K 1) := log_nonneg (le_max_right _ _)
  calc ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := hK a b y ha hb hab hy
    _ ≤ max K 1 * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := by gcongr; exact le_max_left _ _
    _ = exp (log (max K 1) + (1 + ε) * log 4 * y) := by
      rw [exp_add, exp_log (by positivity), rpow_def_of_pos (by norm_num)]
      ring_nf
    _ ≤ exp ((log (max K 1) + (1 + ε) * log 4) * y) := by
      gcongr
      nlinarith

end valuation_height_bounds_4

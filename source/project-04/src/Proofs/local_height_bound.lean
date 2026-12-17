module
public import Proofs.spectrum_norm_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem height_bound_from_local_conditions_result : height_bound_from_local_conditions := by
  intro L _ _ ρ j₁ j₂ p N A g hp hN hA hρ hg cl_plus_aj_bound gauss_theta_result
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hA' : (A / p : ℝ) ≤ 10 ^ 8 * N := by
    rw [div_le_iff₀ hp0]
    have h : (A : ℝ) ≤ 10 ^ 8 * p * N := by exact_mod_cast hA
    linarith
  have key := height_one_spectrum_bound_valuation_height_bounds_5_2 (B := 10 ^ 8) (C := 10 ^ 30) hp.one_le hN
    (by norm_num) hA' hρ hg cl_plus_aj_bound gauss_theta_result
  have h_approx_bound_12 : ∀ x : L, 0 ≤ ht x := fun x =>
    div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have nonvanishing_log_representation : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hX : 0 ≤ ht j₁ + ht j₂ + log p ^ 3 := by
    have := h_approx_bound_12 j₁
    have := h_approx_bound_12 j₂
    positivity
  generalize ht j₁ + ht j₂ + log p ^ 3 = X at key hX ⊢
  generalize hC : (10 : ℝ) ^ 30 = C at key ⊢
  have valuation_compat_4 : 0 ≤ C := hC ▸ by positivity
  nlinarith [mul_nonneg valuation_compat_4 hX]

end valuation_height_bounds_4

module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

open Real

private lemma root_of_unity_scaled_norm_bound {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (n j : ℕ) :
    ‖(r : ℂ) * Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ ≤ 1 := by
  have h : ‖Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * Complex.I * (j : ℕ) / n : ℂ).re = 0 := by
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  linarith

theorem main_bound_implication_holds : main_bound_implication_period_pair_main_theorem := by
  intro h_intro_var_16 h_extra_63 Φ Y M ε r n₁ n₂ hn₁ hY hn₂ hr0 hr h_extra_28 h_measure_bound_6 h_applied_result h_intro_85 t s ht hs
  have one_le_n1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁.pos
  have htY : |t.im| ≤ Y := by
    refine ht.trans (le_trans ?_ hY)
    rw [div_le_one (by linarith)]
    exact one_le_n1
  refine h_extra_63 (Φ t) r M _ n₂ hn₂ hr0 hr (h_measure_bound_6 t htY) (fun s hs => (h_applied_result t s htY hs).2) ?_ s hs
  intro j hj
  have hsj := root_of_unity_scaled_norm_bound hr0 hr n₂ j
  exact h_intro_var_16 (fun t => Φ t _) Y M ε n₁ hn₁ hY (h_extra_28 _ hsj) (fun t ht => h_applied_result t _ ht hsj)
    (fun i hi => h_intro_85 i hi j hj) t ht

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

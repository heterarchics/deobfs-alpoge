module
public import Proofs.complexity_bound_estimates_2

@[expose] public section

namespace bounded_height_framework.distance_completeness
open bounded_height_framework.V.algebraic_independence_bounding

theorem lift_preserves_conjunction_instance : schwarz_lemma_height_bounds := by
  intro hPL h_intro_var2 k_div_r_nonneg hFE hCF G G' hL hS all_evals_vanish hBC cramer_rule_det h_analytic_6 u_ne_zero_2 sum_nonneg_3
  exact ⟨fun formally_smooth_4 => schwarz_lemma_height_bounds.complexity_bound_main_estimate hPL h_intro_var2 k_div_r_nonneg hFE hCF hL.1 hS all_evals_vanish hBC cramer_rule_det h_analytic_6 u_ne_zero_2 sum_nonneg_3 formally_smooth_4
      (fun g d => (schwarz_lemma_height_bounds.lift_bound_with_log_factorial hL g d).1) (fun g d L l_pos => (schwarz_lemma_height_bounds.lift_bound_with_log_factorial hL g d).2 L l_pos),
    fun formally_smooth_4 => schwarz_lemma_height_bounds.complexity_bound_main_estimate hPL h_intro_var2 k_div_r_nonneg hFE hCF hL.1 hS all_evals_vanish hBC cramer_rule_det h_analytic_6 u_ne_zero_2 sum_nonneg_3 formally_smooth_4
      (fun g d => (schwarz_lemma_height_bounds.lift_growth_estimates_d1 hL g d).1) (fun g d L l_pos => (schwarz_lemma_height_bounds.lift_growth_estimates_d1 hL g d).2 L l_pos)⟩

end bounded_height_framework.distance_completeness

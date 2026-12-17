import Proofs.implication_prop_chain
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_6
open bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

namespace lift_growth_bound

private theorem lower_bound_20_b_plus_1 {G G' : ℕ → ℕ} (hL : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') (n : ℕ) : 20 * (n + 1) ≤ G' n := by
  have hG := hL.1
  have h₁ : n + 1 ≤ G^[2] n := hG.up (hG.iterate_g_sum_bound 1 n) (by norm_num)
  have h₂ : 20 ≤ G^[2] n := le_trans (by norm_num) (hG.thousand_le_double_iterate n)
  exact hL.le (hG.entropy_subadditive h₂ h₁) (by norm_num)

end lift_growth_bound

theorem implication_prop_a_diophantine_approximation_main_5_3 : lift_growth_bound := by
  intro h hd hr G G' hL μ _ _
  refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, h hd hr μ⟩
  exact_mod_cast lift_growth_bound.lower_bound_20_b_plus_1 hL (Fintype.card μ)

end bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_6

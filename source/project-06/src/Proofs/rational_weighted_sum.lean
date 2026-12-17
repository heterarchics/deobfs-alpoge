module

public import Proofs.rational_approximation_fiber_bound
public import Proofs.rational_linear_dependence_approx
public import Proofs.sl2_fiber_card_bound
public import Proofs.sigma_one_log_exp_bound

@[expose] public section

namespace valuation_height_bounds_3

theorem rational_weighted_sum_divisibility_main : rational_approximation_with_rational_weights := by
  intro V _ _ _ c₀ c w hw hsum m₁ k hk
  exact sl2z_matrix_congruence.rational_linear_dependence_approx c₀ c hw hsum m₁ hk

theorem sl2_linear_form_fiber_bound_valuation_height_bounds_5_2 : sl2_linear_form_fiber_bound_valuation_height_bounds_5_3 := by
  intro F _ _ _ f hf t
  exact Matrix.SpecialLinearGroup.fiber_card_bound_sl2 f hf t

theorem sigma_log_exp_sum_bound_valuation_height_bounds_5_2 : sigma_log_exp_sum_bound_valuation_height_bounds_5_3 := by
  intro b hb M
  exact ArithmeticFunction.sigma_one_log_exp_sum_bound hb M

end valuation_height_bounds_3

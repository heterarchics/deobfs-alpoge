module

public import Proofs.valuation_log_sum_conditions

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial

theorem main_result_4 : falling_factorial_separable := fun J =>
  ⟨separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => Nat.cast_injective h, by
    rw [falling_factorial_polynomial, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]⟩

end valuation_height_bounds_4

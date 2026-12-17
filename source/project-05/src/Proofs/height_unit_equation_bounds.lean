module
public import Proofs.unit_equation_height_bounds
public import Proofs.valuation_height_bound
public import Proofs.height_field_extension

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem height_bound_implies_height_lower_bound (hN : height_bound_realized_valuation_height_bounds_5_2) (hG : prop_of_valuation_height_bounds_5_2) :
    prop_of_bound :=
  hG _ hN

theorem positive_count_bound_is_positive (B : ℕ → ℕ → ℕ) (d : ℕ) : 0 < bound_d_plus_one_times_sum B d :=
  Nat.mul_pos d.succ_pos (Nat.succ_pos _)

theorem unit_equation_result_from_four_hypotheses (hN : height_bound_realized_valuation_height_bounds_5_2) (hG : prop_of_valuation_height_bounds_5_2)
    (hF : prop_of_conditions_valuation_height_bounds_5_4) (hD : prop_of_valuation_height_bounds_5_3) :
    prop_of_conditions_valuation_height_bounds_5_2 := fun A C hA hC ↦
  hD _ height_invariant_under_field_extension_valuation_height_bounds_5_2 (hF A C _ (positive_count_bound_is_positive _) height_bound_via_valuations_valuation_height_bounds_5_2 hC
    (height_bound_implies_height_lower_bound hN hG) hA)

theorem power_sum_unit_result_from_four_hypotheses (hN : height_bound_realized_valuation_height_bounds_5_2) (hG : prop_of_valuation_height_bounds_5_2)
    (hF : prop_of_conditions_valuation_height_bounds_5_4) (hD : prop_of_valuation_height_bounds_5_4) : prop_of_conditions_valuation_height_bounds_5_3 :=
  fun A C hA hC ↦ hD _ (hF A C _ (positive_count_bound_is_positive _) height_bound_via_valuations_valuation_height_bounds_5_2 hC
    (height_bound_implies_height_lower_bound hN hG) hA)

end valuation_height_bounds_4

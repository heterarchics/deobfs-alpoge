module
public import Proofs.smooth_number_bounds
public import Proofs.recurrence_square_product
public import Proofs.base_g_digits

@[expose] public section

namespace valuation_height_bounds_4

theorem result_under_hypothesis_h (h : smooth_bound_with_extra_hypothesis_valuation_height_bounds_5_2) : smooth_bound_from_pointwise :=
  fun κ C hN ↦ h κ C hN base_g_digit_representation_exists

theorem result_under_hypotheses_h_and_hP (h : smooth_bound_with_extra_hypothesis_valuation_height_bounds_5_2)
    (hP : power_bound_from_smooth_bound_valuation_height_bounds_5_3) : power_bound_from_pointwise :=
  fun κ C hN ↦ hP _ _ (result_under_hypothesis_h h κ C hN)

theorem result_under_hypotheses_h_and_hP_alt (h : smooth_bound_with_extra_hypothesis_valuation_height_bounds_5_2)
    (hP : hillemann_pennycot_bound) : prime_factor_bound_from_pointwise :=
  fun κ C hN ↦ hP _ _ (result_under_hypothesis_h h κ C hN)

theorem result_under_hypotheses_hM (h : recurrence_implies_square_characterization_valuation_height_bounds_5_2)
    (hM : square_implies_product_characterization_valuation_height_bounds_5_2) : recurrence_implies_product_characterization :=
  fun M₁ hB ↦ hM _ (h M₁ hB)

end valuation_height_bounds_4

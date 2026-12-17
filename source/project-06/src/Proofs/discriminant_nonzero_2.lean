module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_3

open PeriodPair

private theorem singular_point_implies_discriminant_zero (L : PeriodPair) {e : ℂ}
    (h₁ : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0) (h₂ : 6 * e ^ 2 - L.g₂ / 2 = 0) :
    weierstrass_discriminant_valuation_height_bounds_5 L = 0 := by
  have hg₂ : L.g₂ = 12 * e ^ 2 := by linear_combination -2 * h₂
  have hg₃ : L.g₃ = -8 * e ^ 3 := by linear_combination -h₁ - e * hg₂
  rw [weierstrass_discriminant_valuation_height_bounds_5, hg₂, hg₃]
  ring

theorem modular_discriminant_nonzero : deriv_weierstrass_p_pole_orders_from_prereqs := by
  intro h_level2_nonvanishing derivation_bound L z
  refine ⟨fun hz => ?_, fun hz h_section_relation => ?_, fun h_section_relation => ?_⟩
  · have hP : meromorphicOrderAt L.weierstrassP z = ((-2 : ℤ) : WithTop ℤ) := by
      rw [L.order_weierstrassP z hz]
      rfl
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hP
  · have han := L.analyticOnNhd_derivWeierstrassP z hz
    have h0 : L.derivWeierstrassP z = 0 := ((h_level2_nonvanishing L).2 z hz).2 h_section_relation
    have kernel_nonzero : 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 ≠ 0 := fun h =>
      (h_level2_nonvanishing L).1 <| singular_point_implies_discriminant_zero L
        (by rw [← L.derivWeierstrassP_sq z hz, h0, zero_pow two_ne_zero]) h
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0
      ((derivation_bound L z hz).2.deriv ▸ kernel_nonzero)]
    rfl
  · have hz : z ∉ L.lattice := fun hz => h_section_relation (by rw [two_mul]; exact add_mem hz hz)
    have han := L.analyticOnNhd_derivWeierstrassP z hz
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.mpr (mt ((h_level2_nonvanishing L).2 z hz).1 h_section_relation)]
    rfl

end valuation_height_bounds_3

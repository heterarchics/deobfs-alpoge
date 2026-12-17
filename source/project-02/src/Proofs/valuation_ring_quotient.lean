import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
open valuation_derivation_degree.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_membership_characterization {D : valuation_finsupp_type k F} {P : place_type_measure_minkowski_constructions k F} {x : F} (hx : x ∈ bounded_element_submodule D) :
    x ∉ bounded_element_submodule (D - scaled_y0 P) ↔ P.1 x = WithZero.exp (D P) := ⟨valuation_equals_exp_of_membership_split hx, non_membership_from_valuation_equals_exp⟩

theorem valuation_of_exp_value {P : place_type_measure_minkowski_constructions k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : P.to_fin_conversion x = -n := valuation_component_from_exp_value h

theorem valuation_exp_implies_nonzero {P : place_type_measure_minkowski_constructions k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : x ≠ 0 := by
  rintro rfl; simp only [map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem valuation_div_subtracts {P : place_type_measure_minkowski_constructions k F} {x y : F} (x0 : x ≠ 0) (residual_vector : y ≠ 0) : P.to_fin_conversion (y / x) = P.to_fin_conversion y - P.to_fin_conversion x := by
  rw [div_eq_mul_inv, P.height_one_valuation_mul residual_vector (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.valuation_int_pow_scales]; ring

variable [IsAlgClosed k] [transcendence_cone_data k F]

theorem valuation_ring_quotient_bound {D : valuation_finsupp_type k F} {x y : F} (hx : x ∈ bounded_element_submodule D) (hy : y ∈ bounded_element_submodule D) (x0 : x ≠ 0) (residual_vector : y ≠ 0)
    (h : ∀ P, P.1 x = WithZero.exp (D P) ∨ P.1 y = WithZero.exp (D P)) :
    (monomial_weight k (y / x))⁻ = monomial_weight k x + D := by
  ext P
  have ex := (mem_bounded_iff_valuation_lower_bound x0).1 hx P
  have eval_mv_poly_map := (mem_bounded_iff_valuation_lower_bound residual_vector).1 hy P
  have e : P.to_fin_conversion (y / x) = P.to_fin_conversion y - P.to_fin_conversion x := by
    rw [div_eq_mul_inv, P.height_one_valuation_mul residual_vector (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.valuation_int_pow_scales]; ring
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.add_apply, valuation_of_element, valuation_of_element, e,
    Finsupp.zero_apply]
  rcases h P with h | h
  · rw [valuation_of_exp_value h]; omega
  · rw [valuation_of_exp_value h]; omega

end bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation

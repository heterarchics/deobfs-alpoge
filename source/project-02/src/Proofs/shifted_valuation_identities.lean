import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.shifted_valuation_divisor
open valuation_derivation_degree.V

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [transcendence_cone_data k F]

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem height_one_valuation_one (P : place_type_measure_minkowski_constructions k F) : P.to_fin_conversion (1 : F) = 0 := by simpa using P.valuation_complex_scalar_zero 1

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem valuation_neg_symmetry (P : place_type_measure_minkowski_constructions k F) (z : F) : P.to_fin_conversion (-z) = P.to_fin_conversion z := by simp [place_type_measure_minkowski_constructions.to_fin_conversion, Valuation.map_neg]

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem valuation_nat_pow_scales (P : place_type_measure_minkowski_constructions k F) (z : F) (n : ℕ) : P.to_fin_conversion (z ^ n) = n * P.to_fin_conversion z := by
  rw [← zpow_natCast, P.valuation_int_pow_scales]

theorem valuation_derivation_formula {d : Derivation k F F} (hd : d ≠ 0) (P : place_type_measure_minkowski_constructions k F) {y : F} (residual_vector : y ≠ 0) (hy : P.1 y < 1) :
    P.to_fin_conversion (d y) = P.to_fin_conversion y - 1 + P.to_fin_conversion (d P.u) := by
  obtain ⟨-, primrec_snd_unpair, u0⟩ := P.valuation_uniformizer_properties
  have e1 : 0 < P.to_fin_conversion y := (P.valuation_of_over_prime_positive residual_vector).2 hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.to_fin_conversion y = n + 1 := ⟨(P.to_fin_conversion y - 1).toNat, by omega⟩
  have un : P.u ^ (n + 1) ≠ 0 := pow_ne_zero _ u0
  have ou : P.to_fin_conversion (P.u ^ (n + 1)) = n + 1 := by rw [valuation_nat_pow_scales, primrec_snd_unpair]; push_cast; ring
  have kronecker_delta_index : y / P.u ^ (n + 1) ≠ 0 := div_ne_zero residual_vector un
  have involution_perm : P.to_fin_conversion (y / P.u ^ (n + 1)) = 0 := by
    have := P.height_one_valuation_mul kronecker_delta_index un
    rw [div_mul_cancel₀ y un, ou, hn] at this
    linarith
  have period_matrix_col0 : P.1 (y / P.u ^ (n + 1)) = 1 := by rw [P.v_factors_through_W kronecker_delta_index, involution_perm]; simp
  have h := derivation_of_unit_times_generator_power hd P period_matrix_col0 (n := n)
  rw [div_mul_cancel₀ y un] at h
  have dimension_shift_under_extension : d P.u ≠ 0 := (derivation_of_unit_nonzero_val hd P primrec_snd_unpair).1
  have e : P.to_fin_conversion (d y) = P.to_fin_conversion (P.u ^ n * d P.u) := by
    simp only [place_type_measure_minkowski_constructions.to_fin_conversion, map_mul, map_pow] at h ⊢
    rw [h]
  rw [e, P.height_one_valuation_mul (pow_ne_zero _ u0) dimension_shift_under_extension, valuation_nat_pow_scales, primrec_snd_unpair, hn]
  ring

def shifted_valuation_shifted_valuation_divisor (x : F) (P : place_type_measure_minkowski_constructions k F) : ℤ := P.to_fin_conversion (x - algebraMap k F (P.ev x))

theorem transcendental_valuation_identity {d : Derivation k F F} (hd : d ≠ 0) {x : F} (hx : d x = 1) (tr : Transcendental k x)
    {C : valuation_finsupp_type k F} (hC : derivation_valuation_condition_valuation_derivation_degree d C) (P : place_type_measure_minkowski_constructions k F) : C P = shifted_valuation_shifted_valuation_divisor x P - 1 := by
  rw [hC P, shifted_valuation_shifted_valuation_divisor]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have residual_vector : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
      tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
    have vanishing_on_invertible_R_matrices : d (x - algebraMap k F (P.ev x)) = 1 := by simp [hx]
    have := valuation_derivation_formula hd P residual_vector (P.valuation_sub_algebra_map_lt_one h)
    rw [vanishing_on_invertible_R_matrices, height_one_valuation_one] at this
    linarith
  · rw [P.ev_eq_zero_of_val_gt_one h, map_zero, sub_zero]
    have x0 : x ≠ 0 := by rintro rfl; simp at h
    have residual_vector : x⁻¹ ≠ 0 := inv_ne_zero x0
    have growth_bound_member : P.to_fin_conversion x⁻¹ = - P.to_fin_conversion x := by rw [← zpow_neg_one, P.valuation_int_pow_scales]; ring
    have hy : P.1 x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have vanishing_on_invertible_R_matrices : d x⁻¹ = -(x⁻¹ ^ 2) := by rw [Derivation.leibniz_inv, hx, smul_eq_mul, mul_one]
    have := valuation_derivation_formula hd P residual_vector hy
    rw [vanishing_on_invertible_R_matrices, valuation_neg_symmetry, valuation_nat_pow_scales, growth_bound_member] at this
    push_cast at this
    linarith

end bounded_height_framework.filter_structure_shift_lift_convexity.shifted_valuation_divisor

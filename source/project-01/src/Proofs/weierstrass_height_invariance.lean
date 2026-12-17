module
public import Proofs.faltings_height_weierstrass

public section

namespace valuation_height_bounds_3

open MeasureTheory

private lemma discriminant_variable_change_transform (W : WeierstrassCurve ℂ)
    (C : WeierstrassCurve.VariableChange ℂ) (x : ℂ) :
    weierstrass_cubic_polynomial (C • W) x = (↑C.u⁻¹ : ℂ) ^ 6 * weierstrass_cubic_polynomial W ((C.u : ℂ) ^ 2 * x + C.r) := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  simp only [weierstrass_cubic_polynomial, WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma integral_affine_substitution_complex (f : ℂ → ℝ) {c : ℂ} (hc : c ≠ 0) (r : ℂ) :
    ∫ x, f (c * x + r) = (‖c‖ ^ 2)⁻¹ * ∫ y, f y := by
  have det_bound_divisibility : LinearMap.det (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2 := by
    rw [show (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = (LinearMap.mulLeft ℂ c).restrictScalars ℝ
      from rfl, LinearMap.det_restrictScalars, LinearMap.det_mulLeft,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ‖c‖ ^ 2 := by positivity
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Measure.map (fun x : ℂ => c * x) volume =
      ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
      (f := LinearMap.mulLeft ℝ c) (by rw [det_bound_divisibility]; exact hpos.ne')
    rw [det_bound_divisibility, abs_of_pos (inv_pos.2 hpos)] at h
    exact h
  calc ∫ x, f (c * x + r) = ∫ x, (fun y => f (y + r)) (c * x) := rfl
    _ = ∫ y, f (y + r) ∂(Measure.map (fun x : ℂ => c * x) volume) :=
      (MeasurableEmbedding.integral_map (f := fun x : ℂ => c * x)
        (Homeomorph.mulLeft₀ c hc).measurableEmbedding (fun y => f (y + r))).symm
    _ = (‖c‖ ^ 2)⁻¹ * ∫ y, f y := by
      rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, integral_smul_measure, integral_add_right_eq_self,
        ENNReal.toReal_ofReal (inv_pos.2 hpos).le, smul_eq_mul]

private lemma c_invariant_scales_under_variable_change (W : WeierstrassCurve ℂ)
    (C : WeierstrassCurve.VariableChange ℂ) :
    complex_archimedean_height_factor (C • W) = ‖(C.u : ℂ)‖ ^ 2 * complex_archimedean_height_factor W := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  have h_sum_elim_eq : (fun x => ‖weierstrass_cubic_polynomial (C • W) x‖⁻¹) =
      fun x => ‖(C.u : ℂ)‖ ^ 6 * (fun y => ‖weierstrass_cubic_polynomial W y‖⁻¹) ((C.u : ℂ) ^ 2 * x + C.r) := by
    funext x
    rw [discriminant_variable_change_transform, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv,
      mul_inv, inv_pow, inv_inv]
  unfold complex_archimedean_height_factor
  rw [h_sum_elim_eq, integral_const_mul,
    integral_affine_substitution_complex (fun y => ‖weierstrass_cubic_polynomial W y‖⁻¹) (pow_ne_zero 2 hu) C.r,
    norm_pow]
  field_simp

theorem height_invariance_under_variable_change_valuation_height_bounds_5_3 : height_invariance_under_variable_change_valuation_height_bounds_5_2 := by
  intro W C
  rw [c_invariant_scales_under_variable_change, WeierstrassCurve.variableChange_Δ, norm_mul, norm_pow,
    Units.val_inv_eq_inv_val, norm_inv]
  field_simp

end valuation_height_bounds_3

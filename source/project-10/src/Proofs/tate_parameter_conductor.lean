module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private noncomputable def variable_change_from_unit (w : ℤ_[p]ˣ) : VariableChange ℤ_[p] := ⟨w⁻¹, 0, 0, 0⟩

private theorem unit_variable_change_preserves_condition (W : WeierstrassCurve ℤ_[p]) (w : ℤ_[p]ˣ) (κ : kodaira_type)
    (h : kodaira_type_classification W κ) : kodaira_type_classification (variable_change_from_unit w • W) κ := by
  have hd : weierstrass_discriminant_expr (variable_change_from_unit w • W) = (w : ℤ_[p]) ^ 12 * weierstrass_discriminant_expr W := by
    simp only [weierstrass_discriminant_expr, variable_change_from_unit, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  have hq : (variable_change_from_unit w • W).a₄ ^ 2 - 4 * (variable_change_from_unit w • W).a₂ * (variable_change_from_unit w • W).a₆ =
      (w : ℤ_[p]) ^ 8 * (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [variable_change_from_unit, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  rcases κ with n | _ | _ | _ | _ | n | _ | _ | _ <;>
  simp_all [kodaira_type_classification, divisibility_conditions, p_divides_a3_a4_a6_b2, type_n_condition, nondivisibility_condition_n,
    variable_change_from_unit, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_b₂, variableChange_b₆, variableChange_b₈,
    variableChange_c₄, variableChange_Δ]


private theorem valuation_invariant_under_integral_variable_change (hT : unique_tate_parameter)
    {W W' : WeierstrassCurve ℤ_[p]} {κ κ' : kodaira_type} (D : VariableChange ℚ_[p])
    (hD : D • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]) (hu : ‖(D.u : ℚ_[p])‖ ≤ 1)
    (hΔ : W'.Δ ≠ 0) (hW : kodaira_type_classification W κ) (hW' : kodaira_type_classification W' κ') :
    κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation := by
  set v : ℤ_[p] := ⟨D.u, hu⟩ with boolean_component_weight
  have h_denominator_one : (v : ℚ_[p]) = D.u := rfl
  set W'' : WeierstrassCurve ℤ_[p] :=
    ⟨v * W'.a₁, v ^ 2 * W'.a₂, v ^ 3 * W'.a₃, v ^ 4 * W'.a₄, v ^ 6 * W'.a₆⟩ with h_witness_cover
  set S : VariableChange ℚ_[p] := ⟨D.u⁻¹, 0, 0, 0⟩ with hS
  have h_weighted_bound_3 : (S * D) • W.baseChange ℚ_[p] = W''.baseChange ℚ_[p] := by
    rw [mul_smul, hD]
    ext <;> simp [hS, h_witness_cover, h_denominator_one, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
  have h_algebra_map_eq_2 : algebraMap ℤ_[p] ℚ_[p] ((1 : ℤ_[p]ˣ) : ℤ_[p]) = (S * D).u := by
    simp [hS, VariableChange.mul_def]
  have : IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := ⟨⟨W, rfl⟩⟩
  have : IsIntegral ℤ_[p] (W''.baseChange ℚ_[p]) := ⟨⟨W'', rfl⟩⟩
  obtain ⟨r, hr⟩ := r_integral_of_u_integral h_weighted_bound_3 h_algebra_map_eq_2
  obtain ⟨s, hs⟩ := s_integral_of_u_integral h_weighted_bound_3 h_algebra_map_eq_2
  obtain ⟨t, ht⟩ := t_integral_of_u_integral h_weighted_bound_3 h_algebra_map_eq_2
  have h_extend_w : W'' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W := by
    refine WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) ?_
    beta_reduce
    rw [← map_variableChange]
    refine h_weighted_bound_3.symm.trans ?_
    congr 1
    ext
    · rw [← h_algebra_map_eq_2]
      simp [VariableChange.map]
    all_goals simp [VariableChange.map, hr, hs, ht]
  have h_symplectic_invariance : weierstrass_variable_change_equivalence W W'' := ⟨r, s, t, h_extend_w⟩
  have algebra_map_delta_ne_zero : W.Δ = W''.Δ := by simp [h_extend_w, variableChange_Δ]
  by_cases hp : (p : ℤ_[p]) ∣ v
  · refine absurd ?_ (hT p W W'' κ h_symplectic_invariance hW).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h_witness_cover]
    · simpa using hp.mul_right W'.a₁
    all_goals exact (pow_dvd_pow_of_dvd hp _).mul_right _
  · obtain ⟨w, hw⟩ : IsUnit v :=
      PadicInt.isUnit_iff.mpr (le_antisymm v.norm_le_one
        (not_lt.mp fun h => hp ((PadicInt.norm_lt_one_iff_dvd v).mp h)))
    have eval2_homogeneous_scaling_compatible_embedding_lifting : W'' = variable_change_from_unit w • W' := by
      ext <;> simp [variable_change_from_unit, h_witness_cover, hw, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, variableChange_a₆]
    refine ⟨(hT p W W'' κ h_symplectic_invariance hW).1 κ' (eval2_homogeneous_scaling_compatible_embedding_lifting ▸ unit_variable_change_preserves_condition W' w κ' hW'), ?_⟩
    have hw0 : (w : ℤ_[p]).valuation = 0 := by
      have h := PadicInt.valuation_mul w.ne_zero w⁻¹.ne_zero
      rw [Units.mul_inv, PadicInt.valuation_one] at h
      omega
    rw [algebra_map_delta_ne_zero, eval2_homogeneous_scaling_compatible_embedding_lifting, variableChange_Δ]
    simp only [variable_change_from_unit, inv_inv]
    rw [PadicInt.valuation_mul (pow_ne_zero _ w.ne_zero) hΔ, PadicInt.valuation_pow, hw0]
    simp

theorem main_result_54 : tate_param_implies_conductor_2 := by
  intro hT p _ E hE W W' κ κ' ⟨C, hC⟩ ⟨C', hC'⟩ hW hW'
  have hD : (C' * C⁻¹) • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p] := by
    rw [← hC, mul_smul, inv_smul_smul, hC']
  have hΔ : ∀ {V : WeierstrassCurve ℤ_[p]} {B : VariableChange ℚ_[p]},
      B • E = V.baseChange ℚ_[p] → V.Δ ≠ 0 := by
    intro V B hB h0
    have h := congr_arg WeierstrassCurve.Δ hB
    simp [WeierstrassCurve.baseChange, variableChange_Δ, map_Δ, h0, hE] at h
  set D := C' * C⁻¹ with h_irred_poly
  rcases le_or_gt ‖(D.u : ℚ_[p])‖ 1 with hu | hu
  · exact valuation_invariant_under_integral_variable_change hT D hD hu (hΔ hC') hW hW'
  · have hu' : ‖(D⁻¹.u : ℚ_[p])‖ ≤ 1 := by
      change ‖((D.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_le_one_of_one_le₀ hu.le
    have h := valuation_invariant_under_integral_variable_change hT D⁻¹ (by rw [← hD, inv_smul_smul]) hu' (hΔ hC) hW' hW
    exact ⟨h.1.symm, h.2.symm⟩

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

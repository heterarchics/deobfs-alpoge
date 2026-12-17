module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

private theorem integral_model_nonzero_discriminant {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]}
    {W : WeierstrassCurve ℤ_[p]} (hE : E.Δ ≠ 0) (hW : isomorphic_over_q_p W E) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE h

theorem conductor_and_bound_implies_result_holds : conductor_and_bound_implies_result := by
  intro h_intro_var_4 homog_poly_span_dim p _ E hE W κ hW hκ
  have hbound := homog_poly_span_dim p W κ (integral_model_nonzero_discriminant hE hW) hκ
  have eval_cons_eq_x : conductor_candidate_set E = {W.Δ.valuation + 1 - κ.kodaira_type_to_nat} := by
    ext f
    refine ⟨?_, fun hf => ⟨W, κ, hW, hκ, by rw [Set.mem_singleton_iff.mp hf]; omega⟩⟩
    rintro ⟨W', κ', hW', hκ', hf⟩
    obtain ⟨rfl, boolean_component_weight⟩ := h_intro_var_4 p E hE W W' κ κ' hW hW' hκ hκ'
    rw [Set.mem_singleton_iff]
    omega
  rw [local_conductor_exponent_weierstrass_curve_modular_arithmetic, eval_cons_eq_x, csInf_singleton]
  omega

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

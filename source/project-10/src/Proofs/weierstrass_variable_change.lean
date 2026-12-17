module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem variable_change_preserves_property (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (E : WeierstrassCurve ℚ_[p]) : isomorphic_over_q_p W (C • E) ↔ isomorphic_over_q_p W E := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D * C, by rw [mul_smul, hD]⟩
  · rintro ⟨D, hD⟩
    exact ⟨D * C⁻¹, by rw [mul_smul, inv_smul_smul, hD]⟩

private theorem variable_change_preserves_invariant (C : VariableChange ℚ_[p]) (E : WeierstrassCurve ℚ_[p]) :
    conductor_candidate_set (C • E) = conductor_candidate_set E := by
  ext f
  simp only [conductor_candidate_set, Set.mem_ofPred_eq, variable_change_preserves_property]

private theorem base_change_commutes_with_variable_change (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    (C • E).baseChange ℚ_[p] = C.baseChange ℚ_[p] • E.baseChange ℚ_[p] :=
  (map_variableChange E C _).symm

theorem main_result_invariant_under_variable_change : invariant_under_variable_change_prop := by
  intro C E
  unfold global_conductor local_conductor_exponent_weierstrass_curve_modular_arithmetic
  refine finprod_congr fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [base_change_commutes_with_variable_change, variable_change_preserves_invariant]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}

private lemma isomorphic_over_q_p.is_elliptic_of_equiv (hW : isomorphic_over_q_p W E) (h : weierstrass_variable_change_equivalence W W') :
    isomorphic_over_q_p W' E := by
  obtain ⟨C, hC⟩ := hW
  obtain ⟨r, s, t, rfl⟩ := h
  refine ⟨VariableChange.baseChange ⟨1, r, s, t⟩ ℚ_[p] * C, ?_⟩
  rw [mul_smul, hC]
  exact map_variableChange _ _ _

private lemma weierstrass_variable_change_equivalence.equiv_preserves_discriminant (h : weierstrass_variable_change_equivalence W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma isomorphic_over_q_p.equiv_nonzero_discriminant (hW : isomorphic_over_q_p W E) (hE : E.Δ ≠ 0) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact hE (by simpa using h)

private lemma isomorphic_over_q_p.scaling_discriminant_by_p12 (hW : isomorphic_over_q_p W E) (h : divisibility_conditions W 1 2 3 4 6) :
    ∃ W₁ : WeierstrassCurve ℤ_[p], isomorphic_over_q_p W₁ E ∧ W.Δ = (p : ℤ_[p]) ^ 12 * W₁.Δ := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩ * C, ?_⟩, ?_⟩
  · rw [mul_smul, hC]
    ext <;> simp [variableChange_def, baseChange, h₁, h₂, h₃, h₄, h₆] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃, h₄, h₆]
    ring

private lemma exists_minimal_model_at_valuation (h_approx_bound_8 : existence_of_special_form) (hE : E.Δ ≠ 0) (n : ℕ) :
    ∀ W : WeierstrassCurve ℤ_[p], W.Δ.valuation = n → isomorphic_over_q_p W E →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), isomorphic_over_q_p W' E ∧ kodaira_type_classification W' κ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  obtain ⟨W', hT, ⟨κ, hκ⟩ | add_order_eq_n⟩ := h_approx_bound_8 p W (hW.equiv_nonzero_discriminant hE)
  · exact ⟨W', κ, hW.is_elliptic_of_equiv hT, hκ⟩
  obtain ⟨W₁, hW₁, hΔ⟩ := (hW.is_elliptic_of_equiv hT).scaling_discriminant_by_p12 add_order_eq_n
  have hΔ₁ : W₁.Δ ≠ 0 := hW₁.equiv_nonzero_discriminant hE
  refine ih _ ?_ W₁ rfl hW₁
  rw [← hn, ← hT.equiv_preserves_discriminant, hΔ, PadicInt.valuation_p_pow_mul _ _ hΔ₁]
  omega

theorem main_special_form_implies_conductor : special_form_implies_conductor := by
  intro h_approx_bound_8 p _ E hE
  obtain ⟨C, hC⟩ := exists_isIntegral ℤ_[p] E
  exact exists_minimal_model_at_valuation h_approx_bound_8 hE _ (integralModel ℤ_[p] (C • E)) rfl
    ⟨C, (baseChange_integralModel_eq ℤ_[p] (C • E)).symm⟩

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

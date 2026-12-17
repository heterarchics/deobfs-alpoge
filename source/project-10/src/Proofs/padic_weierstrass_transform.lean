module

public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padic_int_div_p_iff_zmod_zero_valuation_height_bounds_5 (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem zmod_quadratic_factorization (a₁ a₂ : ZMod p) (h : a₁ ^ 2 + 4 * a₂ = 0) :
    ∃ s : ZMod p, a₁ + 2 * s = 0 ∧ a₂ - s * a₁ - s ^ 2 = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨a₂, ?_⟩
    decide +revert
  · have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    refine ⟨-a₁ / 2, by field_simp; ring, ?_⟩
    field_simp
    linear_combination h

private theorem fiberwise_renaming (W : WeierstrassCurve ℤ_[p]) (hb : (p : ℤ_[p]) ∣ W.b₂) :
    ∃ s : ℤ_[p], (p : ℤ_[p]) ∣ W.a₁ + 2 * s ∧ (p : ℤ_[p]) ∣ W.a₂ - s * W.a₁ - s ^ 2 := by
  rw [padic_int_div_p_iff_zmod_zero_valuation_height_bounds_5] at hb
  obtain ⟨σ, h₁, h₂⟩ := zmod_quadratic_factorization (PadicInt.toZMod W.a₁) (PadicInt.toZMod W.a₂)
    (by simpa [b₂, map_ofNat] using hb)
  refine ⟨(σ.val : ℤ_[p]), ?_, ?_⟩ <;> simpa [padic_int_div_p_iff_zmod_zero_valuation_height_bounds_5, map_ofNat]

private noncomputable def eval_succ_poly (s : ℤ_[p]) : VariableChange ℤ_[p] := ⟨1, 0, s, 0⟩

section valuation_pullback_relations

variable (W : WeierstrassCurve ℤ_[p]) (s : ℤ_[p])

private theorem vc_translation_a1 : (eval_succ_poly s • W).a₁ = W.a₁ + 2 * s := by
  simp [eval_succ_poly, variableChange_def]

private theorem vc_translation_a2 : (eval_succ_poly s • W).a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by
  simp [eval_succ_poly, variableChange_def]

private theorem vc_translation_a3 : (eval_succ_poly s • W).a₃ = W.a₃ := by
  simp [eval_succ_poly, variableChange_def]

private theorem vc_translation_a4 : (eval_succ_poly s • W).a₄ = W.a₄ - s * W.a₃ := by
  simp [eval_succ_poly, variableChange_def]

private theorem vc_translation_a6 : (eval_succ_poly s • W).a₆ = W.a₆ := by
  simp [eval_succ_poly, variableChange_def]

private theorem vc_translation_b2 : (eval_succ_poly s • W).b₂ = W.b₂ := by
  simp [eval_succ_poly, variableChange_b₂]

private theorem vc_translation_b6 : (eval_succ_poly s • W).b₆ = W.b₆ := by
  simp [eval_succ_poly, variableChange_b₆]

private theorem vc_translation_b8 : (eval_succ_poly s • W).b₈ = W.b₈ := by
  simp [eval_succ_poly, variableChange_b₈]

private theorem scalar_mul_preserves_property_valuation_height_bounds_5 (h : p_divides_a3_a4_a6_b2 W) : p_divides_a3_a4_a6_b2 (eval_succ_poly s • W) := by
  obtain ⟨h₃, h₄, h₆, hb⟩ := h
  rw [p_divides_a3_a4_a6_b2, vc_translation_a3, vc_translation_a4, vc_translation_a6, vc_translation_b2]
  exact ⟨h₃, dvd_sub h₄ (dvd_mul_of_dvd_right h₃ s), h₆, hb⟩

end valuation_pullback_relations

private theorem unit_exponents_implication {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ : ℕ}
    (h : divisibility_conditions W i₁ i₂ i₃ i₄ i₆) (h₁ : 1 ≤ i₁) (h₂ : 1 ≤ i₂) (h₃ : 1 ≤ i₃)
    (h₄ : 1 ≤ i₄) (h₆ : 1 ≤ i₆) : divisibility_conditions W 1 1 1 1 1 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem exists_scaling_satisfies_unit_exponents (W : WeierstrassCurve ℤ_[p])
    (h : p_divides_a3_a4_a6_b2 W) : ∃ s : ℤ_[p], divisibility_conditions (eval_succ_poly s • W) 1 1 1 1 1 := by
  obtain ⟨s, h₁, h₂⟩ := fiberwise_renaming W h.2.2.2
  obtain ⟨h₃, h₄, h₆, -⟩ := scalar_mul_preserves_property_valuation_height_bounds_5 W s h
  refine ⟨s, ?_⟩
  simp only [divisibility_conditions, pow_one, vc_translation_a1, vc_translation_a2]
  exact ⟨h₁, h₂, h₃, h₄, h₆⟩

theorem reduction_to_special_form_main : reduction_to_special_form := by
  intro p _ W κ hW hκ
  cases κ with
  | kodaira_type_n n => exact absurd rfl (hκ n)
  | ctor_kodaira_type | kodaira_type_2 | ctor_variant =>
    obtain ⟨s, hs⟩ := exists_scaling_satisfies_unit_exponents W hW.1
    refine ⟨eval_succ_poly s, hs, ?_⟩
    simp only [kodaira_type_classification, vc_translation_a6, vc_translation_b6, vc_translation_b8] at hW ⊢
    exact ⟨scalar_mul_preserves_property_valuation_height_bounds_5 W s hW.1, hW.2⟩
  | kodaira_type_n_2 n =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    cases n with
    | zero => exact unit_exponents_implication hW.1 le_rfl le_rfl (by omega) (by omega) (by omega)
    | succ n =>
      exact unit_exponents_implication hW.1.1 le_rfl le_rfl (by omega) (by omega) (by omega)
  | kodaira_type_ctor | kodaira_type_intro | kodaira_type_variant =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    exact unit_exponents_implication hW.1 le_rfl (by omega) (by omega) (by omega) (by omega)

end valuation_height_bounds_4

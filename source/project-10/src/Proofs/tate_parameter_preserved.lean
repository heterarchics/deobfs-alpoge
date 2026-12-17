module
public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

private lemma ideal_quotient_divisibility_equiv {R : Type*} [CommRing R] {q d a b : R} (hq : q ∣ d)
    (h : Ideal.Quotient.mk (Ideal.span {d}) a = Ideal.Quotient.mk (Ideal.span {d}) b) :
    q ∣ a ↔ q ∣ b := by
  have hab : q ∣ a - b := hq.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  exact ⟨fun ha => by simpa using dvd_sub ha hab, fun hb => by simpa using dvd_add hb hab⟩

private lemma p_adic_valuation_divisibility_equiv {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x.valuation = y.valuation) (j : ℕ) :
    (p : ℤ_[p]) ^ j ∣ x ↔ (p : ℤ_[p]) ^ j ∣ y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx, PadicInt.mem_span_pow_iff_le_valuation y hy, h]

theorem tate_parameter_preservation : tate_param_preservation_approx := by
  intro p _ W W' κ T hT h_nonzero_points_sum h₁ h₂ h₃ h₄ h₆ delta_ne_zero_4 boolean_component_weight hΔ hW
  set f := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ T})
  have h_a4_zero : f W'.a₄ = f W.a₄ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₄)
  have a6_ne_zero_2 : f W'.a₆ = f W.a₆ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₆)
  have is_unit_preserved_under_ring_map : W'.map f = W.map f := by
    ext <;> simp [h₁, h₂, h₃, h_a4_zero, a6_ne_zero_2]
  have hb₂ : W'.b₂ = W.b₂ := by simp [b₂, h₁, h₂]
  have coefficients_integral : f W'.b₆ = f W.b₆ := by simpa using congrArg b₆ is_unit_preserved_under_ring_map
  have coeff_integrality : f W'.b₈ = f W.b₈ := by simpa using congrArg b₈ is_unit_preserved_under_ring_map
  have hc₄ : f W'.c₄ = f W.c₄ := by simpa using congrArg c₄ is_unit_preserved_under_ring_map
  have hdisc : f (weierstrass_discriminant_expr W') = f (weierstrass_discriminant_expr W) := by
    simp only [weierstrass_discriminant_expr, map_sub, map_add, map_mul, map_pow, map_ofNat, h₂, h_a4_zero, a6_ne_zero_2]
  have vec_dot_prop : f (W'.a₄ ^ 2 - 4 * W.a₂ * W'.a₆) = f (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, h_a4_zero, a6_ne_zero_2]
  have tr := fun {a b : ℤ_[p]} (h : f a = f b) {q : ℤ_[p]} (hq : q ∣ (p : ℤ_[p]) ^ T) =>
    ideal_quotient_divisibility_equiv hq h
  have h_eval_ne_zero_8 := p_adic_valuation_divisibility_equiv delta_ne_zero_4 hΔ boolean_component_weight
  cases κ
  case kodaira_type_n_2 n =>
    have hn := h_nonzero_points_sum n rfl
    cases n <;>
      simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
        only [kodaira_type_classification, type_n_condition, nondivisibility_condition_n, divisibility_conditions, h₁, h₂, h₃,
          tr h_a4_zero, tr a6_ne_zero_2, tr coefficients_integral, tr vec_dot_prop, tr hdisc] at hW ⊢ <;>
      exact hW
  all_goals
    simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
      only [kodaira_type_classification, p_divides_a3_a4_a6_b2, divisibility_conditions, h₁, h₂, h₃, hb₂, h_eval_ne_zero_8,
        tr h_a4_zero, tr a6_ne_zero_2, tr coefficients_integral, tr coeff_integrality, tr hc₄] at hW ⊢
    exact hW

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

module

public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private def example_weierstrass_curve : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private lemma curve_discriminant_mod_p : example_weierstrass_curve.Δ = -161051 := by
  simp [example_weierstrass_curve, Δ, b₂, b₄, b₆, b₈]

private lemma curve_c4_mod_p : example_weierstrass_curve.c₄ = 496 := by
  simp [example_weierstrass_curve, c₄, b₂, b₄]

private lemma example_curve_base_change_Q :
    example_weierstrass_curve.baseChange ℚ = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [example_weierstrass_curve]

private lemma valuation_exact_power_dvd {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) (h' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  have h₁ := (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)
  have h₂ := mt (PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).2
    (by rwa [Ideal.mem_span_singleton])
  omega

private lemma conductor_formula_example_curve (cusp_formula_hyp : cusp_count_formula) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : (p : ℤ) ^ n ∣ -161051) (hn' : ¬ (p : ℤ) ^ (n + 1) ∣ -161051)
    (hc : n = 0 ∨ ¬ (p : ℤ) ∣ 496) :
    local_conductor_exponent_weierstrass_curve_modular_arithmetic ((example_weierstrass_curve.baseChange ℚ).baseChange ℚ_[p]) + max n 1 = n + 1 := by
  have hΔ : (example_weierstrass_curve.baseChange ℤ_[p]).Δ = ((-161051 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_Δ, curve_discriminant_mod_p]
  have hc₄ : (example_weierstrass_curve.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_c₄, curve_c4_mod_p]
  have hdvd : (p : ℤ_[p]) ^ n ∣ (example_weierstrass_curve.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have product_rule_arg : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (example_weierstrass_curve.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have group_convolution_form : kodaira_type_classification (example_weierstrass_curve.baseChange ℤ_[p]) (.kodaira_type_n n) := by
    refine ⟨hdvd, product_rule_arg, hc.imp_right fun h => ?_⟩
    rwa [hc₄, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
  have height_bounds_all : isomorphic_over_q_p (example_weierstrass_curve.baseChange ℤ_[p])
      ((example_weierstrass_curve.baseChange ℚ).baseChange ℚ_[p]) := by
    refine ⟨1, ?_⟩
    ext <;> simp [example_weierstrass_curve] <;> norm_cast
  have hE : ((example_weierstrass_curve.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simp [baseChange, map_Δ, curve_discriminant_mod_p]
  simpa [kodaira_type.kodaira_type_to_nat, valuation_exact_power_dvd hdvd product_rule_arg] using
    cusp_formula_hyp p _ hE _ _ height_bounds_all group_convolution_form

theorem implies_concrete_curve_evaluation : cusp_formula_implies_concrete_conductor_11 := by
  intro cusp_formula_hyp
  rw [concrete_curve_global_conductor_equals_11, ← example_curve_base_change_Q, weierstrass_curve_modular_arithmetic.global_conductor,
    finprod_eq_single _ ⟨11, by norm_num⟩]
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h := conductor_formula_example_curve cusp_formula_hyp 11 5 (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
    simp only at h ⊢
    rw [show local_conductor_exponent_weierstrass_curve_modular_arithmetic ((example_weierstrass_curve.baseChange ℚ).baseChange ℚ_[11]) = 1 by omega,
      pow_one]
  · intro q hq
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hq' : (q : ℕ) ≠ 11 := fun h => hq (Subtype.ext h)
    have product_rule_arg : ¬ ((q : ℕ) : ℤ) ∣ -161051 := by
      rw [Int.dvd_neg, show (161051 : ℤ) = ((11 ^ 5 : ℕ) : ℤ) by norm_num,
        Int.natCast_dvd_natCast]
      exact fun h => hq' ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).1 (q.2.dvd_of_dvd_pow h))
    have h := conductor_formula_example_curve cusp_formula_hyp q 0 (by simp) (by simpa using product_rule_arg) (Or.inl rfl)
    rw [show local_conductor_exponent_weierstrass_curve_modular_arithmetic ((example_weierstrass_curve.baseChange ℚ).baseChange ℚ_[q]) = 0 by omega,
      pow_zero]

end valuation_height_bounds_4

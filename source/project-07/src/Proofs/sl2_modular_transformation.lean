module
public import Proofs.sl2z_congruence_invariance
public import Proofs.discriminant_product_formula
public import Proofs.modular_discriminant_transform
public import Proofs.j_invariant_sl2z

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

private lemma map_mul_psi_det_eq_t (g : SL(2, ℤ)) (ψ : mat2_zmod_p p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma poincare_series_coefficient_conditions.sl2_invariance_valuation_height_bounds_5_3 (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) : correction_exponent_valuation_height_bounds_5 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = correction_exponent_valuation_height_bounds_5 c ψ m₀ := by
  unfold correction_exponent_valuation_height_bounds_5
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma coefficient_factorization_valuation_height_bounds_5 (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    main_expression_two_var c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-weighted_cocycle_sum 0 c ψ m₀) * main_expression_single_var c ψ m₀ τ₁ τ₂ *
      Complex.exp (-single_log_series 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (single_log_series 0 c ψ τ₁)
  rw [main_expression_two_var, main_expression_single_var, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma poincare_series_coefficient_conditions.coefficient_ratio_formula (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    main_formula c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ exponent_a c ψ m₀ N₀ *
      (main_expression_single_var c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discriminant_modular_form_valuation_height_bounds_5 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ correction_exponent_valuation_height_bounds_5 c ψ m₀) := by
  have hU := H.exp_discriminant_modular_form_identity ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have delta_ne_zero := ModularForm.discriminant_ne_zero τ₂
  have he := Complex.exp_ne_zero (single_log_series 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have h_sq_le_pow4 : Complex.exp (24 * single_log_series 0 c ψ τ₁) = Complex.exp (single_log_series 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ exponent_a c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (level_factor ψ + p)) / (qParam p τ₁ ^ weighted_cocycle_sum 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((level_factor ψ : ℤ) + p) = ((N₀ * (level_factor ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [exponent_a, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * weighted_cocycle_sum 0 c ψ m₀ = weighted_cocycle_sum 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (level_factor ψ + p)) =
      (discriminant_modular_form_valuation_height_bounds_5 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ /
        Complex.exp (single_log_series 0 c ψ τ₁) ^ 24 := by
    rw [← hU, h_sq_le_pow4]
    field_simp
  have hA : qParam p τ₁ ^ weighted_cocycle_sum 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [main_formula, coefficient_factorization_valuation_height_bounds_5, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ correction_exponent_valuation_height_bounds_5 c ψ m₀ = J
  generalize qParam p τ₁ ^ weighted_cocycle_sum 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * main_expression_single_var c ψ m₀ τ₁ τ₂ ^ 24 *
    discriminant_modular_form_valuation_height_bounds_5 0 ψ τ₁ ^ N₀ * discriminant_modular_form_valuation_height_bounds_5 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

theorem poincare_series_coefficient_conditions.transformation_law (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      main_formula c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          exponent_a c ψ m₀ N₀) * main_formula c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.congruence_invariance_under_sl2z hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := (map_mul_psi_det_eq_t g ψ).trans hψ
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  rw [H.coefficient_ratio_formula ht hψ', H.coefficient_ratio_formula ht hψ, hY τ₁ hτ₁,
    modular_eta_ratio_SL2_invariant (hψ ▸ ht) g τ₂, j_invariant_sl2z_invariance_valuation_height_bounds_5_2, H.sl2_invariance_valuation_height_bounds_5_3 hψ g, ← mul_assoc,
    ← zpow_add₀ hT, sub_add_cancel]

end valuation_height_bounds_4

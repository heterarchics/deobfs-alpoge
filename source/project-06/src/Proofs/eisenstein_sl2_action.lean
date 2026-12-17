module

public import Proofs.sl2_eisenstein_series_invariance
public import Proofs.eisenstein_theta_modular
public import Proofs.modular_discriminant_transform
public import Proofs.j_invariant_sl2z

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

theorem subgroup_type.submodule_predicate_via_naturals.lift_to_pair_construction (hψ : ψ.submodule_predicate_via_naturals t) (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p) * ψ).submodule_predicate_via_naturals t := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  exact hψ.left (h ▸ one_ne_zero)

private lemma good_coefficient_system.coefficient_invariant_under_sl2_action (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (g : SL(2, ℤ)) : quadratic_exponent_sum c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = quadratic_exponent_sum c ψ m₀ := by
  unfold quadratic_exponent_sum
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma coefficient_factorization_valuation_height_bounds_5 (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    main_expression_two_var c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-weighted_cocycle_sum 0 c ψ m₀) * eisenstein_series_factor c ψ m₀ τ₁ τ₂ *
      Complex.exp (-single_log_series 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (single_log_series 0 c ψ τ₁)
  rw [main_expression_two_var, eisenstein_series_factor, Complex.exp_add, Complex.exp_neg]
  field_simp

theorem good_coefficient_system.q_expansion_formula (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) (τ₁ τ₂ : ℍ) :
    main_formula c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ exponent_a c ψ m₀ N₀ *
      (eisenstein_series_factor c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (12 * card_le_pow_self 0 c ψ none) * scaled_product_term 1 c ψ N₀ τ₂) *
        ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * product_over_levels (ext 0 ψ N₀) τ₁) / (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0) := by
  have hU := H.modular_form_expansion_identity hψ τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hE := zpow_ne_zero (c ψ 0 0) (div_ne_zero (ModularForm.discriminant_ne_zero τ₁) (pow_ne_zero p hT))
  have he := Complex.exp_ne_zero (single_log_series 0 c ψ τ₁)
  have h_sq_le_pow4 : Complex.exp (24 * single_log_series 0 c ψ τ₁) = Complex.exp (single_log_series 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hA : qParam p τ₁ ^ weighted_cocycle_sum 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [main_formula, coefficient_factorization_valuation_height_bounds_5, exponent_a, zpow_sub₀ hT, mul_comm (24 : ℤ), _root_.zpow_mul, zpow_ofNat,
    _root_.zpow_neg, Complex.exp_neg, scaled_product_term, theta_series_multiplicative, ← (div_eq_iff hE).2 hU, h_sq_le_pow4]
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0 = E at hE ⊢
  generalize (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀ = J
  generalize qParam p τ₁ ^ weighted_cocycle_sum 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  field_simp

theorem good_coefficient_system.sl2_transformation_law (H : good_coefficient_system t N₀ m₀ c F) (_ht : t ≠ 0)
    (hψ : ψ.submodule_predicate_via_naturals t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      main_formula c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          exponent_a c ψ m₀ N₀) * main_formula c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.sl2_action_invariance_of hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).submodule_predicate_via_naturals t := hψ.lift_to_pair_construction g
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.q_expansion_formula hψ', H.q_expansion_formula hψ, h0, hY τ₁ hτ₁,
    H.sl2z_transform_weight_factor hψ g τ₂, ext0_invariant_under_left_mult (g := g.1.map ((↑) : ℤ → ZMod p)) (by simp [modular_forms_core.H.reduction_mod_N_preserves_det]), j_invariant_sl2z_invariance_valuation_height_bounds_5_2, H.coefficient_invariant_under_sl2_action hψ g, ← mul_assoc (qParam p τ₁ ^ (_ : ℤ)),
    ← zpow_add₀ hT, sub_add_cancel]

end modular_forms_core.E

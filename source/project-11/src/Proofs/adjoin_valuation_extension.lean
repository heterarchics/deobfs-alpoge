import Proofs.trace_defect_vanishing

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem adjoin_simple_gen_is_top_char_p_frobenius_coefficients (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem valuation_extension_let_instance {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (c : k) (b : place_type_measure_minkowski_constructions k k⟮x⟯) :
    letI := transcendental_restrict_scalars_finite_dim_applied (k := k) hx;
    -1 ≤ b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  obtain ⟨e, -, he⟩ := algebraically_closed_val_divisor_equiv (adjoin_simple_gen_is_top_char_p_frobenius_coefficients (k := k) x)
  rw [← valuation_of_element, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x)
include hx

theorem trivial_instance_under_hypothesis (h : F) :
    letI := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
    haveI : Nonempty (place_type_measure_minkowski_constructions k k⟮x⟯) := inferInstance
    ∀ b : place_type_measure_minkowski_constructions k k⟮x⟯, ∑ᶠ (Q : place_type_measure_minkowski_constructions k F) (_ : (adjoin_simple_to_algebraic_closure x).project_x Q = b), scaled_hensel_lift_root k x Q h =
      scaled_hensel_lift_root k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  intro b
  have hg := adjoin_simple_gen_transcendental_separable hx
  set ξ := AdjoinSimple.gen k x with h_xi_def
  have gen_eq_x : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have xi_ne_zero : ξ ≠ 0 := fun e => hx.1 (by
    rw [← gen_eq_x, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  ·
    set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have kernel_nonzero : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.to_fin_conversion w = 1 :=
      le_antisymm (valuation_extension_let_instance hx _ b).2 ((b.int_valuation_of_residue_char_positive kernel_nonzero).2 (b.valuation_sub_algebra_map_lt_one hle))
    have hwK : transcendental_separable_char_p_frobenius_coefficients k w := (smooth_point_nonvanishing_derivatives hg).2 (by
      rw [hw, map_sub, derivation_at_smooth_point_evaluates_to_one hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have w_eq_x_sub : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, gen_eq_x]
      rfl
    have h_aeval_eq_map : transcendental_separable_char_p_frobenius_coefficients k (w : F) := (smooth_point_nonvanishing_derivatives hx).2 (by
      rw [w_eq_x_sub, map_sub, derivation_at_smooth_point_evaluates_to_one hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have iterated_shift_composition : dual_derivation k w ξ = 1 := by
      rw [← derivation_at_smooth_point_evaluates_to_one hwK, hw, map_sub (dual_derivation k (ξ - _)) ξ, Derivation.map_algebraMap, sub_zero]
    have vec_val_fin_to_nat_valued : dual_derivation k (w : F) x = 1 := by
      rw [← derivation_at_smooth_point_evaluates_to_one h_aeval_eq_map, w_eq_x_sub, map_sub (dual_derivation k (x - _)) x, Derivation.map_algebraMap,
        sub_zero]
    rw [valuation_argument_scaling hwK hg, iterated_shift_composition, mul_one,
      ← trace_as_sum_over_valuations hx w hwK h_aeval_eq_map b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [valuation_argument_scaling h_aeval_eq_map hx, vec_val_fin_to_nat_valued, mul_one]
  ·
    have hi : transcendental_separable_char_p_frobenius_coefficients k ξ⁻¹ := (smooth_point_nonvanishing_derivatives hg).2 (by
      rw [Derivation.leibniz_inv, derivation_at_smooth_point_evaluates_to_one hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero xi_ne_zero))
    have hx0 : x ≠ 0 := fun e => xi_ne_zero (Subtype.ext (gen_eq_x.trans e))
    have not_in_separation : transcendental_separable_char_p_frobenius_coefficients k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, gen_eq_x]
      exact (smooth_point_nonvanishing_derivatives hx).2 (by
        rw [Derivation.leibniz_inv, derivation_at_smooth_point_evaluates_to_one hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have iterated_shift_composition : dual_derivation k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (dual_derivation k ξ⁻¹).leibniz_inv ξ
      rw [derivation_at_smooth_point_evaluates_to_one hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * dual_derivation k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (dual_derivation k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ xi_ne_zero, mul_pow, mul_assoc, e',
        mul_neg_one]
    have vec_val_fin_to_nat_valued : dual_derivation k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (dual_derivation k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, gen_eq_x], derivation_at_smooth_point_evaluates_to_one not_in_separation,
        smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * dual_derivation k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by linear_combination e
      rw [IntermediateField.coe_inv, gen_eq_x] at e'
      rw [← one_mul (dual_derivation k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0, mul_pow,
        mul_assoc, IntermediateField.coe_inv, gen_eq_x, e', mul_neg_one]
    have add_order_eq_n : b.to_fin_conversion ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.nonneg_int_valuation_when_val_le_one ξ).1 h0)
    have obtain_result_2 : b.to_fin_conversion ξ = -1 := by
      have := (valuation_extension_let_instance hx 0 b).1
      rw [map_zero, sub_zero, ← h_xi_def] at this
      omega
    have hb1 : b.to_fin_conversion ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree, obtain_result_2]
      norm_num
    have key := trace_as_sum_over_valuations hx ξ⁻¹ hi not_in_separation b hb1 (h * -x ^ 2)
    rw [valuation_argument_scaling hi hg, iterated_shift_composition]
    have pred_trace : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← pred_trace, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [valuation_argument_scaling not_in_separation hx, vec_val_fin_to_nat_valued]

end multivariate_polynomial_homogeneous.valuation_trace_derivations

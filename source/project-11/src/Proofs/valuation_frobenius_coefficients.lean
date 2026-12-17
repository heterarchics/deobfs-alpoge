import Proofs.smooth_point_derivations

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_pow_eq_exp (P : place_type_measure_minkowski_constructions k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.valuation_uniformizer_properties.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem residue_mul_residue_inverse {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) :
    dual_derivation k P.u x * dual_derivation k x P.u = 1 := by
  rw [← derivation_chain_rule_valuation_trace_derivations (unit_of_regular_function_is_smooth P) hx, derivation_at_smooth_point_evaluates_to_one (unit_of_regular_function_is_smooth P)]

private theorem eq_neg_char_p_frobenius_coefficients {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) :
    valuation_via_derivation k x P = -P.to_fin_conversion (dual_derivation k x P.u) := by
  have h := residue_mul_residue_inverse hx P
  have h1 : dual_derivation k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : dual_derivation k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.valuation_mul_valuation_padic_decomposition h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.valuation_base_field_trivial] at this
  rw [valuation_via_derivation]
  omega

theorem eq_char_p_frobenius_coefficients {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) : finsupp_valuation k x P = valuation_via_derivation k x P := by
  have hd : dual_derivation k x ≠ 0 := fun e => by
    simpa [e] using derivation_at_smooth_point_evaluates_to_one hx
  obtain ⟨W, hW⟩ := existence_of_witness_for_nonzero_derivation hd
  have hfin : (Function.support fun P : place_type_measure_minkowski_constructions k F => valuation_via_derivation k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, eq_neg_char_p_frobenius_coefficients hx Q] using hQ
  simp only [finsupp_valuation, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem additive_char_p_frobenius_coefficients_2 {x t : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (ht : transcendental_separable_char_p_frobenius_coefficients k t) :
    finsupp_valuation k t = finsupp_valuation k x + monomial_weight k (dual_derivation k x t) := by
  ext P
  have h1 : dual_derivation k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one (residue_mul_residue_inverse hx P)
  have h2 : dual_derivation k x t ≠ 0 := (smooth_point_nonvanishing_derivatives hx).1 ht
  rw [Finsupp.add_apply, eq_char_p_frobenius_coefficients hx, eq_char_p_frobenius_coefficients ht, valuation_of_element, valuation_via_derivation, valuation_via_derivation,
    derivation_chain_rule_valuation_trace_derivations (unit_of_regular_function_is_smooth P) hx, P.valuation_mul_valuation_padic_decomposition h1 h2]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem exists_unit_times_uniformizer_pow (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.to_fin_conversion f := by
  refine ⟨f * P.u ^ (-P.to_fin_conversion f), ?_, ?_⟩
  · rw [map_mul, valuation_pow_eq_exp, P.v_as_polynomial_in_V hf, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.valuation_uniformizer_properties.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem residue_valuation_le_one (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (dual_derivation k P.u f) ≤ 1 := by
  have := derivation_val_bound_by_generator (dual_derivation k P.u) P hf
  rwa [derivation_at_smooth_point_evaluates_to_one (unit_of_regular_function_is_smooth P), map_one] at this

private theorem residue_mul_pow_expansion (P : place_type_measure_minkowski_constructions k F) (w : F) (n : ℤ) :
    dual_derivation k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * dual_derivation k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, derivation_at_smooth_point_evaluates_to_one (unit_of_regular_function_is_smooth P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem valuation_shift_bound_char_p_frobenius_coefficients (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : f ≠ 0) :
    P.1 (dual_derivation k P.u f) ≤ WithZero.exp (1 - P.to_fin_conversion f) := by
  obtain ⟨w, hw, hfw⟩ := exists_unit_times_uniformizer_pow P hf
  conv_lhs => rw [hfw]
  rw [residue_mul_pow_expansion]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, valuation_pow_eq_exp, neg_sub]
    exact mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P _)
  · rw [map_mul, valuation_pow_eq_exp]
    exact (mul_le_of_le_one_right' (residue_valuation_le_one P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem valuation_shift_nonzero_and_val (P : place_type_measure_minkowski_constructions k F) {f : F} (hf : f ≠ 0) (hn : (P.to_fin_conversion f : k) ≠ 0) :
    dual_derivation k P.u f ≠ 0 ∧ P.to_fin_conversion (dual_derivation k P.u f) = P.to_fin_conversion f - 1 := by
  obtain ⟨w, hw, hfw⟩ := exists_unit_times_uniformizer_pow P hf
  have h1 : P.1 (algebraMap k F (P.to_fin_conversion f : k) * w * P.u ^ (P.to_fin_conversion f - 1)) =
      WithZero.exp (1 - P.to_fin_conversion f) := by
    rw [map_mul, map_mul, hw, mul_one, valuation_pow_eq_exp, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.to_fin_conversion f * dual_derivation k P.u w) < WithZero.exp (1 - P.to_fin_conversion f) := by
    rw [map_mul, valuation_pow_eq_exp]
    exact (mul_le_of_le_one_right' (residue_valuation_le_one P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have boolean_component_weight : P.1 (dual_derivation k P.u f) = WithZero.exp (1 - P.to_fin_conversion f) := by
    conv_lhs => rw [hfw]
    rw [residue_mul_pow_expansion, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : dual_derivation k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at boolean_component_weight
    exact WithZero.exp_ne_zero boolean_component_weight.symm
  refine ⟨h0, ?_⟩
  rw [place_type_measure_minkowski_constructions.to_fin_conversion, boolean_component_weight, WithZero.log_exp]
  omega

end multivariate_polynomial_homogeneous.valuation_trace_derivations

module
public import Proofs.valuation_pair_existence

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendence_cone_data k L] [IsAlgClosed index_degree] [transcendence_cone_data index_degree sum_type_with_bool_pair]

open Classical in
theorem transcendental_reduction_element.exists_point_with_prescribed_valuation {t : L} (ht : R.transcendental_reduction_element t) (hg : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair)
    {P : place_type_measure_minkowski_constructions k L} {Q : place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair} (hP : P.1 t ≤ 1) (hQ : Q.1 (R.reduce_element t) ≤ 1) :
    ∃ a ∈ bounded_lift_subalgebra k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.reduce_element a ≠ 0 ∧
      Q.to_fin_conversion (R.reduce_element a) = if R.witt_congruence_pair t P Q then 1 else 0 := by
  have h_local_bound_7 : t ∈ R.W := ht.mem
  have h_formally_rational_2 : t ∈ bounded_lift_subalgebra k t := valuation_unit_ball_membership.2 fun _ h => h
  by_cases frame_derivative_formula : P.ev t ∈ R.base_valuation_subring
  · obtain ⟨Q', hQ'⟩ := ht.approximation_by hg hP frame_derivative_formula
    have corollary_Q : R.reduce_element t ≠ 0 := fun e => ht.transcendental (by rw [e]; exact isAlgebraic_zero)
    obtain ⟨m₀, hm⟩ := approximation_with_prescribed_valuation ht.transcendental hQ'.witte_coeff_bound
    obtain ⟨b, h_b_in_product, b_ne_zero_x, b_exists, h_lin_indep_9⟩ := hm m₀ le_rfl {Q}
    have b_in_bounded_lift : b ∈ bounded_lift_subalgebra index_degree (R.reduce_element t) := ((rr_space_membership_characterization corollary_Q m₀).1 h_b_in_product).1
    obtain ⟨f, h_bound_87, h_orthogonal_6, hfb⟩ := ht.integral_closure_element_lifting hg b_in_bounded_lift
    have hPf : P.1 f ≤ 1 := valuation_unit_ball_membership.1 h_bound_87 P hP
    have homogeneous_form_eval_diophantine_approximation_main_2 : P.ev f ∈ R.base_valuation_subring := ht.ev_polynomial_valuation_bound h_bound_87 h_orthogonal_6 hP frame_derivative_formula
    have s_comp_c_eq : algebraMap k L (P.ev f) ∈ R.W := ValuationSubring.mem_comap.1 homogeneous_form_eval_diophantine_approximation_main_2
    have valuation_ratio_lt_one : Q'.1 b < 1 := (Q'.valuation_of_over_prime_positive b_ne_zero_x).1 (by rw [b_exists]; exact one_pos)
    have hres : R.reduce_element (f - algebraMap k L (P.ev f)) = b := by
      rw [coeff_sub_derivation_preserves_valuation_lt_one_group h_orthogonal_6 s_comp_c_eq, valuation_compat_algebraMap, ← hQ'.witte_congruence f h_bound_87 h_orthogonal_6, hfb,
        (Q'.residue_map_eq_zero_iff valuation_ratio_lt_one.le).2 valuation_ratio_lt_one, map_zero, sub_zero]
    refine ⟨f - algebraMap k L (P.ev f), sub_mem h_bound_87 (Subalgebra.algebraMap_mem _ _), sub_mem h_orthogonal_6 s_comp_c_eq,
      P.valuation_sub_algebra_map_lt_one hPf, by rw [hres]; exact b_ne_zero_x, ?_⟩
    rw [hres]
    by_cases h_transpose_mul_inv : Q = Q'
    · subst h_transpose_mul_inv
      rw [ite_eq_left hQ', b_exists]
    · have hn : ¬R.witt_congruence_pair t P Q := fun h => h_transpose_mul_inv (ht.valuation_pair_uniqueness hg h hQ')
      rw [ite_eq_right hn, h_lin_indep_9 Q (Finset.mem_singleton_self _) h_transpose_mul_inv, Finsupp.smul_apply,
        inverse_valuation_zero_iff.2 hQ, smul_zero, neg_zero]
  · have hc0 : P.ev t ≠ 0 := fun e => frame_derivative_formula (e ▸ zero_mem _)
    have s_comp_c_eq : algebraMap k L (P.ev t) ∉ R.W := fun h => frame_derivative_formula (ValuationSubring.mem_comap.2 h)
    have h_val_lt_one_4 : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L (P.ev t)⁻¹) < 1 := by
      rw [map_inv₀]
      exact (R.valuation_map_derivation_preserves_valuation_lt_one_group.one_lt_val_iff ((_root_.map_ne_zero _).2 hc0)).1
        (not_le.1 fun h => s_comp_c_eq (mem_ring_iff_val_le_one.2 h))
    have h_inv_in_ring_3 : algebraMap k L (P.ev t)⁻¹ ∈ R.W := mem_ring_iff_val_le_one.2 h_val_lt_one_4.le
    have h_bounded_support_3 : algebraMap k L (P.ev t)⁻¹ * t ∈ R.W := mul_mem h_inv_in_ring_3 h_local_bound_7
    have H_product_rule : R.reduce_element (algebraMap k L (P.ev t)⁻¹ * t) = 0 := by
      rw [coeff_eq_zero_iff_val_lt_one h_bounded_support_3, map_mul]
      exact mul_lt_one_of_lt_of_le h_val_lt_one_4 (mem_ring_iff_val_le_one.1 h_local_bound_7)
    have hres : R.reduce_element (1 - algebraMap k L (P.ev t)⁻¹ * t) = 1 := by
      rw [coeff_sub_derivation_preserves_valuation_lt_one_group (one_mem _) h_bounded_support_3, H_product_rule, coeff_one_2, sub_zero]
    have ha : 1 - algebraMap k L (P.ev t)⁻¹ * t =
        -(algebraMap k L (P.ev t)⁻¹ * (t - algebraMap k L (P.ev t))) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      ring
    refine ⟨1 - algebraMap k L (P.ev t)⁻¹ * t,
      sub_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _) h_formally_rational_2),
      sub_mem (one_mem _) h_bounded_support_3, ?_, by rw [hres]; exact one_ne_zero, ?_⟩
    · rw [ha, Valuation.map_neg, map_mul, P.2.2 _ (inv_ne_zero hc0), one_mul]
      exact P.valuation_sub_algebra_map_lt_one hP
    · rw [ite_eq_right fun h => frame_derivative_formula h.ev_polynomial_valuation_bound, hres]
      simp [place_type_measure_minkowski_constructions.to_fin_conversion]

theorem degree_preservation_with_transcendental.exists_splitting_map (h : R.degree_preservation_with_transcendental) : ∃ sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair, ∀ Q : place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair, ∃ t : L,
    R.transcendental_reduction_element t ∧ Q.1 (R.reduce_element t) ≤ 1 ∧ ∀ P, R.witt_congruence_pair t P Q → sp P = Q := by
  obtain ⟨x, hx⟩ := h.h_trans_reduction
  have hg := h.v_rank_eq_g
  have hx0 : x ≠ 0 := fun e => hx.transcendental (by rw [e, product_nonneg_series_coeff_neg_one]; exact isAlgebraic_zero)
  have h_val_nonzero_6 : R.reduce_element x ≠ 0 := fun e => hx.transcendental (by rw [e]; exact isAlgebraic_zero)
  have place_unit_product_eq_one : ∀ P : place_type_measure_minkowski_constructions k L, P.1 x ≤ 1 → P.1 x⁻¹ ≤ 1 → P.ev x * P.ev x⁻¹ = 1 := fun P h1 h2 => by
    rw [← P.val_X_multiplicative h1 h2, mul_inv_cancel₀ hx0]
    exact P.valuation_residue_unique (by simp)
  have key : ∀ P : place_type_measure_minkowski_constructions k L, ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring) →
      P.1 x⁻¹ ≤ 1 ∧ P.ev x⁻¹ ∈ R.base_valuation_subring := by
    intro P hP
    by_cases h1 : P.1 x ≤ 1
    · have homogeneous_form_eval_diophantine_approximation_main_2 : P.ev x ∉ R.base_valuation_subring := fun h2 => hP ⟨h1, h2⟩
      have kernel_nonzero : P.ev x ≠ 0 := fun e => homogeneous_form_eval_diophantine_approximation_main_2 (e ▸ zero_mem _)
      have hx1 : P.1 x = 1 := le_antisymm h1 (not_lt.1 fun hl => kernel_nonzero ((P.residue_map_eq_zero_iff h1).2 hl))
      have hxi : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
      refine ⟨hxi, ?_⟩
      rw [eq_inv_of_mul_eq_one_right (place_unit_product_eq_one P h1 hxi)]
      exact (R.base_valuation_subring.mem_or_inv_mem _).resolve_left homogeneous_form_eval_diophantine_approximation_main_2
    · have hlt : P.1 x⁻¹ < 1 := by
        exact (P.1.one_lt_val_iff hx0).1 (not_le.1 h1)
      refine ⟨hlt.le, ?_⟩
      rw [(P.residue_map_eq_zero_iff hlt.le).2 hlt]
      exact zero_mem _
  have ex : ∀ P : place_type_measure_minkowski_constructions k L, ∃ Q : place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair, (P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring → R.witt_congruence_pair x P Q) ∧
      (¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring) → R.witt_congruence_pair x⁻¹ P Q) := by
    intro P
    by_cases hP : P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring
    · obtain ⟨Q, hQ⟩ := hx.approximation_by hg hP.1 hP.2
      exact ⟨Q, fun _ => hQ, fun h => absurd hP h⟩
    · obtain ⟨Q, hQ⟩ := hx.one_inv_x.approximation_by hg (key P hP).1 (key P hP).2
      exact ⟨Q, fun h => absurd h hP, fun _ => hQ⟩
  choose sp homogeneous_submodule_as_span using ex
  refine ⟨sp, fun Q => ?_⟩
  by_cases hQ : Q.1 (R.reduce_element x) ≤ 1
  · exact ⟨x, hx, hQ, fun P hPQ => hx.valuation_pair_uniqueness hg ((homogeneous_submodule_as_span P).1 ⟨hPQ.le_one, hPQ.ev_polynomial_valuation_bound⟩) hPQ⟩
  · have hQi : Q.1 (R.reduce_element x⁻¹) < 1 := by
      rw [valuation_of_inverse_derivation_preserves_valuation_lt_one_group]
      exact (Q.1.one_lt_val_iff h_val_nonzero_6).1 (not_le.1 hQ)
    refine ⟨x⁻¹, hx.one_inv_x, hQi.le, fun P hPQ => ?_⟩
    have hn : ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring) := by
      rintro ⟨h1, h2⟩
      have hmul := place_unit_product_eq_one P h1 hPQ.le_one
      have h0 : R.reduce_base_element (P.ev x⁻¹) = 0 := by
        rw [← hPQ.witte_congruence x⁻¹ (valuation_unit_ball_membership.2 fun _ h => h) hx.one_inv_x.mem]
        exact (Q.residue_map_eq_zero_iff hQi.le).2 hQi
      have e := congrArg R.ring_hom_of_val
        (show (⟨P.ev x, h2⟩ * ⟨P.ev x⁻¹, hPQ.ev_polynomial_valuation_bound⟩ : R.base_valuation_subring) = 1 from Subtype.ext hmul)
      rw [map_mul, map_one, ← valuation_coe_subtype, ← valuation_coe_subtype] at e
      rw [show ((⟨P.ev x⁻¹, hPQ.ev_polynomial_valuation_bound⟩ : R.base_valuation_subring) : k) = P.ev x⁻¹ from rfl, h0, mul_zero] at e
      exact zero_ne_one e
    exact hx.one_inv_x.valuation_pair_uniqueness hg ((homogeneous_submodule_as_span P).2 hn) hPQ

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

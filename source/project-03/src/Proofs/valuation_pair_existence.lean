module
public import Proofs.transcendence_degree_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
variable (R) in
structure witt_congruence_pair (t : L) (P : place_type_measure_minkowski_constructions k L) (Q : place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair) : Prop where
  le_one : P.1 t ≤ 1
  polynomial_eval_preserves_membership : P.ev t ∈ R.base_valuation_subring
  witte_coeff_bound : Q.1 (R.reduce_element t) ≤ 1
  witte_congruence : ∀ f ∈ bounded_lift_subalgebra k t, f ∈ R.W → Q.ev (R.reduce_element f) = R.reduce_base_element (P.ev f)

variable {t : L}

theorem transcendental_reduction_element.approximation_by_integral_element_gaussian_theta_transformations (ht : R.transcendental_reduction_element t) (hg : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair) {P : place_type_measure_minkowski_constructions k L}
    (hP : P.1 t ≤ 1) (boolean_component_weight : P.ev t ∈ R.base_valuation_subring) : ∃ Q, R.witt_congruence_pair t P Q := by
  have htA : R.reduce_element t ∈ bounded_lift_subalgebra index_degree (R.reduce_element t) := valuation_unit_ball_membership.2 fun _ h => h
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ f ∈ bounded_lift_subalgebra k t, f ∈ R.W → f - algebraMap k L (P.ev f) ∈ bounded_lift_subalgebra k t ∧
      f - algebraMap k L (P.ev f) ∈ R.W ∧
      R.reduce_element (f - algebraMap k L (P.ev f)) = R.reduce_element f - algebraMap index_degree sum_type_with_bool_pair (R.reduce_base_element (P.ev f)) ∧
      R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L (P.ev (f - algebraMap k L (P.ev f)))) < 1 := by
    intro f hf h_orthogonal_5
    have he := ht.polynomial_eval_preserves_membership hf h_orthogonal_5 hP boolean_component_weight
    refine ⟨sub_mem hf (Subalgebra.algebraMap_mem _ _), sub_mem h_orthogonal_5 he, by
      rw [coeff_sub_derivation_preserves_valuation_lt_one_group h_orthogonal_5 he, valuation_compat_algebraMap], ?_⟩
    rw [P.ev_eq_section_hom (a := 0) (by simpa using P.ring_hom_to_spec_construction (hf P hP))]
    simp
  let I : Ideal (bounded_lift_subalgebra index_degree (R.reduce_element t)) :=
    { carrier := {b | ∃ f ∈ bounded_lift_subalgebra k t, f ∈ R.W ∧ R.reduce_element f = b ∧
        R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L (P.ev f)) < 1}
      add_mem' := by
        rintro a b ⟨f, hf, h_orthogonal_5, bilinear_form_add_left_pointwise_product_bilinear_shift, hfv⟩ ⟨g, hg', h_monomial_in, hgb, coeff_eval_eq⟩
        refine ⟨f + g, add_mem hf hg', add_mem h_orthogonal_5 h_monomial_in, by
          rw [residue_add h_orthogonal_5 h_monomial_in, bilinear_form_add_left_pointwise_product_bilinear_shift, hgb, Subalgebra.coe_add], ?_⟩
        rw [P.ev_add_tree_pullback_submodule (hf P hP) (hg' P hP), map_add]
        exact R.valuation_map_derivation_preserves_valuation_lt_one_group.map_add_lt hfv coeff_eval_eq
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp, by
        rw [P.ev_eq_section_hom (a := 0) (by simp)]
        simp⟩
      smul_mem' := by
        rintro c b ⟨f, hf, h_orthogonal_5, hfb, hfv⟩
        obtain ⟨g, hg', h_monomial_in, alg_elem_in_bot_over_alg_closed⟩ := ht.integral_closure_element_lifting hg c.2
        have independent_on_Z := ht.polynomial_eval_preserves_membership hg' h_monomial_in hP boolean_component_weight
        refine ⟨g * f, mul_mem hg' hf, mul_mem h_monomial_in h_orthogonal_5, by
          rw [coeff_mul_2 h_monomial_in h_orthogonal_5, alg_elem_in_bot_over_alg_closed, hfb, smul_eq_mul, Subalgebra.coe_mul], ?_⟩
        rw [P.ev_mul_valuation_derivation_degree (hg' P hP) (hf P hP), map_mul, map_mul]
        exact (mul_le_of_le_one_left' (mem_ring_iff_val_le_one.1 independent_on_Z)).trans_lt hfv }
  have h0 : I ≠ ⊥ := by
    refine (Submodule.ne_bot_iff I).2 ⟨⟨R.reduce_element t - algebraMap index_degree sum_type_with_bool_pair (R.reduce_base_element (P.ev t)),
      sub_mem htA (Subalgebra.algebraMap_mem _ _)⟩, ?_, fun e => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := homogeneous_form_eval_diophantine_approximation_main_2 t (valuation_unit_ball_membership.2 fun _ h => h) ht.mem
      exact ⟨_, h1, h2, h3, h4⟩
    · have e' : R.reduce_element t = algebraMap index_degree sum_type_with_bool_pair (R.reduce_base_element (P.ev t)) :=
        sub_eq_zero.1 (congrArg Subtype.val e)
      exact ht.transcendental (e' ▸ isAlgebraic_algebraMap _)
  have h1 : I ≠ ⊤ := by
    refine (Ideal.ne_top_iff_one I).2 fun ⟨f, hf, h_orthogonal_5, hf1, hfv⟩ => ?_
    have h_monomial_in : f - 1 ∈ R.W := sub_mem h_orthogonal_5 (one_mem _)
    have coeff_eval_eq : R.valuation_map_derivation_preserves_valuation_lt_one_group (f - 1) < 1 := by
      rw [← coeff_eq_zero_iff_val_lt_one h_monomial_in, coeff_sub_derivation_preserves_valuation_lt_one_group h_orthogonal_5 (one_mem _), hf1]
      simp
    rcases eq_or_ne (f - 1) 0 with h | h
    · rw [sub_eq_zero.1 h, P.ev_eq_section_hom (a := 1) (by simp), map_one, map_one] at hfv
      exact lt_irrefl _ hfv
    obtain ⟨c, hc⟩ := ht.scalar_normalization_existence h
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have s_comp_c_eq : c • (f - 1) ∈ R.W := mem_ring_iff_val_le_one.2 hc.le
    have hermitian_matrix_eq : c • (f - 1) ∈ bounded_lift_subalgebra k t := Subalgebra.smul_mem _ (sub_mem hf (one_mem _)) c
    have hce := ht.polynomial_eval_preserves_membership hermitian_matrix_eq s_comp_c_eq hP boolean_component_weight
    have h_inverse_ratio : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L c⁻¹) = R.valuation_map_derivation_preserves_valuation_lt_one_group (f - 1) := by
      rw [Algebra.smul_def, map_mul] at hc
      rw [map_inv₀, map_inv₀, eq_inv_of_mul_eq_one_right hc]
    have hf' : f = 1 + algebraMap k L c⁻¹ * (c • (f - 1)) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      ring
    have hPc : P.1 (algebraMap k L c⁻¹) ≤ 1 := (P.2.2 _ (inv_ne_zero hc0)).le
    rw [hf', P.ev_add_tree_pullback_submodule (by simp) ((map_mul _ _ _).trans_le (mul_le_one' hPc (hermitian_matrix_eq P hP))),
      P.ev_mul_valuation_derivation_degree hPc (hermitian_matrix_eq P hP), P.ev_eq_section_hom (f := (1 : L)) (a := 1) (by simp),
      P.ev_eq_section_hom (f := algebraMap k L c⁻¹) (a := c⁻¹) (by simp), map_add, map_one,
      R.valuation_map_derivation_preserves_valuation_lt_one_group.map_one_add_of_lt] at hfv
    · exact lt_irrefl _ hfv
    rw [map_mul, map_mul, h_inverse_ratio]
    exact (mul_le_of_le_one_right' (mem_ring_iff_val_le_one.1 hce)).trans_lt coeff_eval_eq
  obtain ⟨Q, bounded_section_degree, weighted_sum_def⟩ := ideal_gives_place (bounded_lift_subalgebra index_degree (R.reduce_element t)) I h0 h1
  refine ⟨Q, hP, boolean_component_weight, bounded_section_degree _ htA, fun f hf h_orthogonal_5 => Q.ev_eq_section_hom ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := homogeneous_form_eval_diophantine_approximation_main_2 f hf h_orthogonal_5
  exact weighted_sum_def ⟨_, sub_mem (ht.ring_hom_preserves_membership hf) (Subalgebra.algebraMap_mem _ _)⟩
    ⟨_, h1, h2, h3, h4⟩

theorem transcendental_reduction_element.valuation_pair_uniqueness (ht : R.transcendental_reduction_element t) (hg : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair) {P : place_type_measure_minkowski_constructions k L}
    {Q Q' : place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair} (h : R.witt_congruence_pair t P Q) (h' : R.witt_congruence_pair t P Q') : Q = Q' := by
  by_contra kernel_nonzero
  obtain ⟨m₀, hm⟩ := approximation_with_prescribed_valuation ht.transcendental h.witte_coeff_bound
  obtain ⟨b, hb, index_three, h_b_ne_zero_2, b_exists⟩ := hm m₀ le_rfl {Q'}
  have h_base_change_zero : Q'.valuation_log_val b = 0 := by
    rw [b_exists Q' (Finset.mem_singleton_self _) (Ne.symm kernel_nonzero), Finsupp.smul_apply,
      inverse_valuation_zero_iff.2 h'.witte_coeff_bound, smul_zero, neg_zero]
  have bound_le_t : b ∈ bounded_lift_subalgebra index_degree (R.reduce_element t) := fun Q'' h_pderiv_ne_zero => (hb Q'').trans (by
    rw [Finsupp.smul_apply, inverse_valuation_zero_iff.2 h_pderiv_ne_zero, smul_zero, WithZero.exp_zero])
  obtain ⟨f, hf, h_orthogonal_5, rfl⟩ := ht.integral_closure_element_lifting hg bound_le_t
  have h_log_height_nonneg_2 : Q.ev (R.reduce_element f) = 0 :=
    (Q.ev_eq_zero_iff_val_lt_one ((Q.valuation_le_one_implies_int_val_nonneg _).1 (by omega))).2 ((Q.valuation_of_over_prime_positive index_three).1 (by omega))
  have h_q_prime_pos : Q'.ev (R.reduce_element f) ≠ 0 := fun e =>
    absurd ((Q'.valuation_of_over_prime_positive index_three).2 ((Q'.ev_eq_zero_iff_val_lt_one ((Q'.valuation_le_one_implies_int_val_nonneg _).1 h_base_change_zero.ge)).1 e)) (by omega)
  exact h_q_prime_pos ((h'.witte_congruence f hf h_orthogonal_5).trans ((h.witte_congruence f hf h_orthogonal_5).symm.trans h_log_height_nonneg_2))

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

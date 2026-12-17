module
public import Proofs.transcendence_degree_valuation
import Proofs.valuation_exponential_condition

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]

variable {sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
theorem map_domain_preserves_degree (sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair) (D : derivation_structure_standard_etale_charts k L) : (D.mapDomain sp).degree = D.degree :=
  Finsupp.degree_mapDomain sp D

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
theorem map_domain_nonneg_and_bound (sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair) {D : derivation_structure_standard_etale_charts k L} (hD : 0 ≤ D) (P : place_type_measure_minkowski_constructions k L) :
    0 ≤ D.mapDomain sp ∧ D P ≤ D.mapDomain sp (sp P) := by
  classical
  refine ⟨Finsupp.mapDomain_nonneg hD, ?_⟩
  have h_prod_bound_2 : 0 ≤ D - Finsupp.single P (D P) := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · simpa [Finsupp.single_apply, hQ.symm] using hD Q
  have hsplit : D = Finsupp.single P (D P) + (D - Finsupp.single P (D P)) := by abel
  have e := congrArg (fun E => E.mapDomain sp (sp P)) hsplit
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
    Finsupp.single_eq_same] at e
  have := Finsupp.mapDomain_nonneg (f := sp) h_prod_bound_2 (sp P)
  rw [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem preserves_divisor_support.cyclotomic_map_domain_commutes (homogeneous_submodule_as_span : R.preserves_divisor_support sp) {f : L} (hf : R.valuation_map_derivation_preserves_valuation_lt_one_group f = 1) :
    monomial_weight index_degree (R.reduce_element f) = (monomial_weight k f).mapDomain sp := by
  have hfb : R.reduce_element f ≠ 0 := residue_nonzero_iff_val_eq_one.2 hf
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hfb residue_zero_residue_map_valuation_subring_2
  have hmem : f ∈ bounded_element_submodule (-monomial_weight k f) := (mem_divisor_module_iff rational_in_zmultiples_implies_zero).2 (by simp)
  have hle := (mem_divisor_module_iff hfb).1 (homogeneous_submodule_as_span _ f hmem)
  have hn : Finsupp.mapDomain sp (-monomial_weight k f) = -Finsupp.mapDomain sp (monomial_weight k f) :=
    map_neg (Finsupp.mapDomain.addMonoidHom sp) _
  rw [hn] at hle
  have e := finsupp_antisymm_of_le_degree (D := -monomial_weight index_degree (R.reduce_element f)) (E := -(monomial_weight k f).mapDomain sp)
    (by rw [← sub_nonneg, sub_neg_eq_add]; simpa [add_comm] using hle)
    (by rw [map_neg, map_neg, map_domain_preserves_degree, valuation_degree_zero, valuation_degree_zero])
  exact neg_inj.1 e

theorem preserves_divisor_support.inverse_cyclotomic_map_domain_commutes (homogeneous_submodule_as_span : R.preserves_divisor_support sp) {t : L} (ht : R.transcendental_reduction_element t) :
    (monomial_weight index_degree (R.reduce_element t))⁻ = (monomial_weight k t)⁻.mapDomain sp := by
  have product_valuation_bound_relation_valuation_construction : R.reduce_element t ≠ 0 := fun e => ht.transcendental (e ▸ isAlgebraic_zero)
  have hle := (mem_divisor_module_iff product_valuation_bound_relation_valuation_construction).1 (homogeneous_submodule_as_span _ t (element_in_own_valuation_ball t))
  refine finsupp_antisymm_of_le_degree ?_ (by rw [map_domain_preserves_degree, ht.inverse_degree_preserved])
  rw [negPart_def]
  refine sup_le ?_ (Finsupp.mapDomain_nonneg (negPart_nonneg _))
  rw [← sub_nonneg, sub_neg_eq_add]
  simpa [add_comm] using hle

theorem degree_preservation_with_transcendental.content_map_domain_eq (h : R.degree_preservation_with_transcendental) {D : derivation_structure_standard_etale_charts k L}
    (hD : 2 * (genus_2 k L : ℤ) - 1 ≤ D.degree) : bounded_dimension (D.mapDomain sp) = bounded_dimension D := by
  have e₁ := degree_plus_one_identity hD
  have e₂ := degree_plus_one_identity (k := index_degree) (L := sum_type_with_bool_pair) (D := D.mapDomain sp)
    (by rw [map_domain_preserves_degree, ← h.different_exponent_formula]; exact hD)
  rw [map_domain_preserves_degree, ← h.different_exponent_formula] at e₂
  omega

theorem preserves_divisor_support.annihilator_map_domain_eq (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (h : R.degree_preservation_with_transcendental) {D : derivation_structure_standard_etale_charts k L}
    (hD : 2 * (genus_2 k L : ℤ) - 1 ≤ D.degree) : R.span_of_reduced_submodule (bounded_element_submodule D) = bounded_element_submodule (D.mapDomain sp) := by
  obtain ⟨t, ht⟩ := h.h_trans_reduction
  exact ht.scalar_extension_rank_equality_implies_surjectivity (fun f hf => homogeneous_submodule_as_span D f hf) (h.content_map_domain_eq hD).le

theorem preserves_divisor_support.eval_eq_neg_deriv_at_nonzero_point (homogeneous_submodule_as_span : R.preserves_divisor_support sp) {D : derivation_structure_standard_etale_charts k L} {s : L}
    (hs : s ∈ bounded_element_submodule D) (h0 : R.reduce_element s ≠ 0) {P : place_type_measure_minkowski_constructions k L}
    (hP : (sp P).valuation_log_val (R.reduce_element s) = -D.mapDomain sp (sp P)) : P.valuation_log_val s = -D P := by
  have boolean_component_weight : R.valuation_map_derivation_preserves_valuation_lt_one_group s = 1 := residue_nonzero_iff_val_eq_one.1 h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 residue_zero_residue_map_valuation_subring_2
  have hE : 0 ≤ monomial_weight k s + D := (mem_divisor_module_iff hs0).1 hs
  have key := (map_domain_nonneg_and_bound sp hE P).2
  rw [Finsupp.mapDomain_add, ← homogeneous_submodule_as_span.cyclotomic_map_domain_commutes boolean_component_weight, Finsupp.add_apply, Finsupp.add_apply, valuation_of_element,
    valuation_of_element, hP] at key
  have lo := (mem_bounded_iff_valuation_lower_bound hs0).1 hs P
  omega

theorem transcendental_element_degree_bound_derivation_preserves_valuation_lt_one_group {x : L} (hx : Transcendental index_degree (R.reduce_element x)) {D : derivation_structure_standard_etale_charts k L} (hD : 0 ≤ D)
    (hm : x ∈ bounded_element_submodule D) (hd : D.degree ≤ (monomial_weight index_degree (R.reduce_element x))⁻.degree) : R.transcendental_reduction_element x := by
  have boolean_component_weight := transcendental_element_maps_to_one hx
  have hxk : Transcendental k x := transcendental_over_base_field hx
  have hx0 : x ≠ 0 := fun e => hxk (e ▸ isAlgebraic_zero)
  refine ⟨mem_ring_iff_val_le_one.2 boolean_component_weight.le, hx, le_antisymm (finrank_bound_by_rational_function_field hx) ?_⟩
  have hle : (monomial_weight k x)⁻ ≤ D := by
    rw [negPart_def]
    refine sup_le ?_ hD
    rw [← sub_nonneg, sub_neg_eq_add]
    simpa [add_comm] using (mem_divisor_module_iff hx0).1 hm
  have total_coeff_degree : (monomial_weight k x)⁻.degree ≤ D.degree := by
    have := transcendental_valuation_approximation.finsupp_nonneg_degree_nonneg (sub_nonneg.2 hle)
    rw [map_sub] at this
    omega
  have a := transcendental_negative_degree hxk
  have b := transcendental_negative_degree hx
  omega

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

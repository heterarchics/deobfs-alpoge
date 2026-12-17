module
public import Proofs.splitting_valuation_point
public import Proofs.cyclotomic_map_domain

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
private theorem prod_withzero_exp_eq_exp_sum {ι : Type} (s : Finset ι) (x : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (x i) = WithZero.exp (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, WithZero.exp_add]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
private theorem gauss_norm_pow_le_exp_neg {P : place_type_measure_minkowski_constructions k L} {a : L} (ha : P.1 a < 1) (n : ℕ) :
    P.1 (a ^ n) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, show -(n : ℤ) = n • (-1 : ℤ) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le (transcendental_valuation_approximation.valuation_agreement_on_integral_closure.1 ha) n

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
private theorem mapDomain_support_sum (D : derivation_structure_standard_etale_charts k L) (Q : place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair) [DecidableEq (place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair)] :
    D.mapDomain sp Q = ∑ P ∈ D.support, if sp P = Q then D P else 0 := by
  simp [Finsupp.mapDomain, Finsupp.single_apply, Finsupp.sum]

theorem norm_preserved_under_mapDomain (hg : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair) (homogeneous_submodule_as_span : ∀ Q : place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair, ∃ t : L,
      R.transcendental_reduction_element t ∧ Q.1 (R.reduce_element t) ≤ 1 ∧ ∀ P, R.witt_congruence_pair t P Q → sp P = Q)
    {D : derivation_structure_standard_etale_charts k L} (hD : 0 ≤ D) {f : L} (hf : f ∈ bounded_element_submodule D) : R.reduce_element f ∈ bounded_element_submodule (D.mapDomain sp) := by
  classical
  by_cases h_orthogonal_5 : f ∈ R.W
  swap
  · rw [coeff_of_not_mem_support h_orthogonal_5]
    exact zero_mem _
  refine mem_bounded_iff_valuation_bound.2 fun Q => ?_
  obtain ⟨t, ht, hQ, box_extension_bound⟩ := homogeneous_submodule_as_span Q
  set S := D.support.filter fun P => P.1 t ≤ 1 with hS
  have hloc : ∀ P ∈ S, ∃ a ∈ bounded_lift_subalgebra k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.reduce_element a ≠ 0 ∧
      Q.valuation_log_val (R.reduce_element a) = if R.witt_congruence_pair t P Q then 1 else 0 := fun P hP =>
    ht.exists_point_with_prescribed_valuation hg (Finset.mem_filter.1 hP).2 hQ
  choose! a h_succ_le_pow_two a_not_mem_w h_in_annihilator ha0 h_log_deriv using hloc
  have logHeight_nat_bound : ∀ P, ((D P).toNat : ℤ) = D P := fun P => Int.toNat_of_nonneg (hD P)
  have hgA : f * ∏ P ∈ S, a P ^ (D P).toNat ∈ bounded_lift_subalgebra k t := by
    refine valuation_unit_ball_membership.2 fun P' hP' => ?_
    rw [map_mul, map_prod]
    by_cases h_mem_or_not : P' ∈ S
    · rw [← Finset.mul_prod_erase S _ h_mem_or_not]
      have h2 : P'.1 (a P' ^ (D P').toNat) ≤ WithZero.exp (-(D P')) := by
        simpa [logHeight_nat_bound] using gauss_norm_pow_le_exp_neg (h_in_annihilator P' h_mem_or_not) (D P').toNat
      have h3 : ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat) ≤ 1 := Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (valuation_unit_ball_membership.1 (h_succ_le_pow_two P (Finset.mem_of_mem_erase hP)) P' hP') _
      calc P'.1 f * (P'.1 (a P' ^ (D P').toNat) * ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat))
          ≤ WithZero.exp (D P') * (WithZero.exp (-(D P')) * 1) :=
            mul_le_mul' (mem_bounded_iff_valuation_bound.1 hf P') (mul_le_mul' h2 h3)
        _ = 1 := by rw [mul_one, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    · have h_divisor : D P' = 0 := by
        by_contra h
        exact h_mem_or_not (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hP'⟩)
      have h1 : P'.1 f ≤ 1 := by simpa [h_divisor] using mem_bounded_iff_valuation_bound.1 hf P'
      exact mul_le_one' h1 (Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (valuation_unit_ball_membership.1 (h_succ_le_pow_two P hP) P' hP') _)
  have hpW : ∀ P ∈ S, a P ^ (D P).toNat ∈ R.W := fun P hP => pow_mem (a_not_mem_w P hP) _
  have h_mem_univ_2 := valuation_unit_ball_membership.1 (ht.ring_hom_preserves_membership hgA) Q hQ
  rw [coeff_mul_2 h_orthogonal_5 (prod_mem hpW), coeff_finset_prod hpW, map_mul, map_prod] at h_mem_univ_2
  let c : place_type_measure_minkowski_constructions k L → ℤ := fun P => if R.witt_congruence_pair t P Q then D P else 0
  have hfac : ∀ P ∈ S, Q.1 (R.reduce_element (a P ^ (D P).toNat)) = WithZero.exp (-c P) := by
    intro P hP
    rw [coeff_pow_x, map_pow, Q.v_as_polynomial_in_V (ha0 P hP), h_log_deriv P hP, ← WithZero.exp_nsmul]
    congr 1
    by_cases hN : R.witt_congruence_pair t P Q
    · simp [c, hN, logHeight_nat_bound]
    · simp [c, hN]
  rw [Finset.prod_congr rfl hfac, prod_withzero_exp_eq_exp_sum, Finset.sum_neg_distrib] at h_mem_univ_2
  have hc : ∑ P ∈ S, c P ≤ D.mapDomain sp Q := by
    rw [mapDomain_support_sum]
    calc ∑ P ∈ S, c P ≤ ∑ P ∈ S, if sp P = Q then D P else 0 := Finset.sum_le_sum fun P _ => by
          by_cases hN : R.witt_congruence_pair t P Q
          · simp [c, hN, box_extension_bound P hN]
          · simp only [c, hN, ite_false]
            split_ifs
            · exact hD P
            · exact le_rfl
      _ ≤ ∑ P ∈ D.support, if sp P = Q then D P else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => by
            split_ifs
            · exact hD P
            · exact le_rfl
  calc Q.1 (R.reduce_element f)
      = Q.1 (R.reduce_element f) * WithZero.exp (-∑ P ∈ S, c P) * WithZero.exp (∑ P ∈ S, c P) := by
        rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
    _ ≤ 1 * WithZero.exp (∑ P ∈ S, c P) := mul_le_mul' h_mem_univ_2 le_rfl
    _ ≤ WithZero.exp (D.mapDomain sp Q) := by rw [one_mul]; exact WithZero.exp_le_exp.2 hc

theorem degree_preservation_with_transcendental.implies_main_condition (h : R.degree_preservation_with_transcendental)
    (homogeneous_submodule_as_span : ∀ D : derivation_structure_standard_etale_charts k L, 0 ≤ D → ∀ f ∈ bounded_element_submodule D, R.reduce_element f ∈ bounded_element_submodule (D.mapDomain sp)) : R.preserves_divisor_support sp := by
  intro D f hf
  by_cases h_orthogonal_5 : f ∈ R.W
  swap
  · rw [coeff_of_not_mem_support h_orthogonal_5]
    exact zero_mem _
  obtain ⟨t, ht⟩ := h.h_trans_reduction
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (place_type_measure_minkowski_constructions k L))
  set E : derivation_structure_standard_etale_charts k L := D⁻ + (2 * genus_2 k L) • scaled_base_point P₀ with hE
  have existence_special_eigenvector : 0 ≤ (2 * genus_2 k L) • scaled_base_point P₀ := nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) _
  have h_e_eq_zero : 0 ≤ E := add_nonneg (negPart_nonneg D) existence_special_eigenvector
  have finrank_bound_3 : 2 * (genus_2 k L : ℤ) ≤ E.degree := by
    have := transcendental_valuation_approximation.finsupp_nonneg_degree_nonneg (negPart_nonneg D)
    rw [hE, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hDE : 0 ≤ D + E := by
    rw [hE, ← add_assoc]
    refine add_nonneg ?_ existence_special_eigenvector
    have := neg_le_negPart D
    rwa [neg_le_iff_add_nonneg, add_comm] at this
  have h_degree_eq_7 : (E.mapDomain sp).degree = E.degree := map_domain_preserves_degree sp E
  have hres : R.span_of_reduced_submodule (bounded_element_submodule E) = bounded_element_submodule (E.mapDomain sp) := by
    refine ht.scalar_extension_rank_equality_implies_surjectivity (homogeneous_submodule_as_span E h_e_eq_zero) ?_
    have h1 := degree_plus_one_identity (k := k) (L := L) (D := E) (by omega)
    have h2 := degree_plus_one_identity (k := index_degree) (L := sum_type_with_bool_pair) (D := E.mapDomain sp) (by rw [h_degree_eq_7, ← h.different_exponent_formula]; omega)
    rw [← h.different_exponent_formula, h_degree_eq_7] at h2
    unfold bounded_dimension at h1 h2
    omega
  refine mem_bounded_iff_valuation_bound.2 fun Q => ?_
  obtain ⟨ub, select_local_pick_structure, h_eventually_eq, bound_val⟩ := existence_bounded_function_valuation (k := index_degree) (L := sum_type_with_bool_pair) (D := E.mapDomain sp)
    (by rw [h_degree_eq_7, ← h.different_exponent_formula]; exact finrank_bound_3) {Q}
  obtain ⟨u, u_exists_x, hiff_2, rfl⟩ := image_submodule_iff.1 (hres ▸ select_local_pick_structure)
  have hfu := homogeneous_submodule_as_span (D + E) hDE (f * u) (valuation_set_mul_closed_valuation_derivation_degree hf u_exists_x)
  rw [coeff_mul_2 h_orthogonal_5 hiff_2, Finsupp.mapDomain_add] at hfu
  have hQ := mem_bounded_iff_valuation_bound.1 hfu Q
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add, Q.v_as_polynomial_in_V h_eventually_eq, bound_val Q (Finset.mem_singleton_self Q),
    neg_neg] at hQ
  exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 WithZero.exp_ne_zero)).1 hQ

theorem degree_preservation_with_transcendental.exists_something_from_relation (h : R.degree_preservation_with_transcendental) : ∃ sp, R.preserves_divisor_support sp := by
  obtain ⟨sp, homogeneous_submodule_as_span⟩ := h.exists_splitting_map
  exact ⟨sp, h.implies_main_condition fun _ hD _ hf => norm_preserved_under_mapDomain h.different_exponent_formula homogeneous_submodule_as_span hD hf⟩

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

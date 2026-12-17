module
public import Proofs.iterated_aeval_subring
public import Proofs.separating_element_specialization
public import Proofs.cyclotomic_map_domain
public import Proofs.valuation_linear_recurrence

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}

theorem aeval_aeval_map_ring_hom_compat {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : C) (p : A[X][Y]) :
    aevalAeval x y (p.map (mapRingHom (algebraMap A B))) = aevalAeval x y p := by
  have h : ((aevalAeval x y : B[X][Y] →ₐ[B] C) : B[X][Y] →+* C).comp (mapRingHom (mapRingHom (algebraMap A B))) =
      ((aevalAeval x y : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_map_algebraMap]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem aeval_aeval_algebra_map_commute {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : B) (p : A[X][Y]) :
    algebraMap B C (aevalAeval x y p) = aevalAeval (algebraMap B C x) (algebraMap B C y) p := by
  have h : (algebraMap B C).comp ((aevalAeval x y : A[X][Y] →ₐ[A] B) : A[X][Y] →+* B) =
      ((aevalAeval (algebraMap B C x) (algebraMap B C y) : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_algebraMap_apply]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem monic_degree_bound_X_pow_minus_G {A : Type} [CommRing A] [Nontrivial A] {G : A[X]} (h : G.Monic) :
    (X ^ G.natDegree - G).degree < (G.natDegree : WithBot ℕ) := by
  have h1 : (X ^ G.natDegree : A[X]).degree = G.natDegree := degree_X_pow _
  calc _ < (X ^ G.natDegree : A[X]).degree :=
        degree_sub_lt_left (by rw [h1, degree_eq_natDegree h.ne_zero]) (monic_X_pow _).ne_zero
          (by rw [leadingCoeff_X_pow, h.leadingCoeff])
    _ = _ := h1

theorem valuation_preserves_construction {io : Type} [Fintype io] {c : ℕ} {e : io → L} (he : ∀ a, e a ∈ R.W)
    (la : io → Fin (c + 1)) :
    weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la ∈ R.W ∧ R.reduce_element (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la) = weighted_sum_eval_linear_recurrence_and_polynomial_bounds (fun a => R.reduce_element (e a)) la := by
  have hn : ∀ m : ℕ, (m : L) ∈ R.W ∧ R.reduce_element (m : L) = m := fun m => by
    have h := R.coeff_coe_subtype (m : R.W)
    rw [map_natCast] at h
    exact ⟨(m : R.W).2, by simpa using h⟩
  have hmem : ∀ a, ((la a : ℕ) : L) * e a ∈ R.W := fun a => mul_mem (hn _).1 (he a)
  refine ⟨R.W.sum_mem fun a _ => hmem a, ?_⟩
  unfold weighted_sum_eval_linear_recurrence_and_polynomial_bounds
  rw [R.coeff_finset_sum_derivation_preserves_valuation_lt_one_group fun a _ => hmem a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.coeff_mul_2 (hn _).1 (he a), (hn _).2]

variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair} {A : derivation_structure_standard_etale_charts k L} {s : Fin 3 → L}

theorem preserves_divisor_support.map_domain_transfer (homogeneous_submodule_as_span : R.preserves_divisor_support sp) {f : L} (hf : f ∈ bounded_element_submodule A) {P : place_type_measure_minkowski_constructions k L}
    (hP : valuation_exponential_condition (A.mapDomain sp) (R.reduce_element f) (sp P)) : valuation_exponential_condition A f P := by
  have h0 : R.reduce_element f ≠ 0 := hP.ne_zero_of_equiv
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  exact (relation_iff_eval_eq_neg rational_in_zmultiples_implies_zero).2 (homogeneous_submodule_as_span.eval_eq_neg_deriv_at_nonzero_point hf h0 ((relation_iff_eval_eq_neg h0).1 hP))

theorem preserves_divisor_support.lift_and_integral_basis (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (hs : ∀ i, s i ∈ bounded_element_submodule A)
    (hW : ∀ i, s i ∈ R.W) (hc : triple_valuation_structure (A.mapDomain sp) fun i => R.reduce_element (s i)) :
    triple_valuation_structure A s ∧ ratio_first_third s ∈ R.W ∧ R.reduce_element (ratio_first_second s) = ratio_first_second (fun i => R.reduce_element (s i)) ∧
      R.reduce_element (ratio_first_third s) = ratio_first_third (fun i => R.reduce_element (s i)) ∧
      R.base_change_fiber_data (ratio_first_second s) fun j : Fin (finrank k⟮ratio_first_second s⟯ L) => ratio_first_third s ^ (j : ℕ) := by
  have hc0 := hc.ne_zero_of_equiv
  have h0 : R.valuation_map_derivation_preserves_valuation_lt_one_group (s 0) = 1 := R.residue_nonzero_iff_val_eq_one.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.valuation_of_quotient_derivation_preserves_valuation_lt_one_group (hW 1) h0
  obtain ⟨hy_witness, hyr⟩ := R.valuation_of_quotient_derivation_preserves_valuation_lt_one_group (hW 2) h0
  have witte_coeff_linear : R.reduce_element (ratio_first_second s) = ratio_first_second fun i => R.reduce_element (s i) := hxr
  have h_degree_weight_eq : ratio_first_second s ∈ R.W := hxW
  have y_in_wg : ratio_first_third s ∈ R.W := hy_witness
  have witte_vec_coeff_map : R.reduce_element (ratio_first_third s) = ratio_first_third fun i => R.reduce_element (s i) := hyr
  have kernel_nonzero : ∀ i, R.reduce_element (s i) ≠ 0 → s i ≠ 0 := fun i h h' => h (by rw [h']; simp)
  have h_generic : ∀ P, valuation_exponential_condition A (s 0) P ∨ valuation_exponential_condition A (s 1) P := fun P =>
    (hc.free (sp P)).imp (homogeneous_submodule_as_span.map_domain_transfer (hs 0)) (homogeneous_submodule_as_span.map_domain_transfer (hs 1))
  have pred_trace : Transcendental index_degree (R.reduce_element (ratio_first_second s)) := witte_coeff_linear ▸ hc.transcendental
  have factorial_divisibility_preservation : R.transcendental_reduction_element (ratio_first_second s) := by
    refine ⟨h_degree_weight_eq, pred_trace, ?_⟩
    have h1 := hc.finrank_eq_minpoly_degree
    have h2 : ((monomial_weight k (s 1 / s 0))⁻).degree = finrank k⟮ratio_first_second s⟯ L :=
      transcendental_negative_degree (transcendental_over_base_field pred_trace)
    rw [valuation_of_ratio_equals_valuation_plus_A (hs 0) (hs 1) (kernel_nonzero 0 hc0.1) (kernel_nonzero 1 hc0.2) h_generic, map_add, valuation_degree_zero, zero_add] at h2
    rw [map_domain_preserves_degree, ← witte_coeff_linear] at h1
    exact_mod_cast h1.trans h2
  have hfr := factorial_divisibility_preservation.algebraic_power_basis_from_generator y_in_wg (by rw [witte_coeff_linear, witte_vec_coeff_map]; exact hc.adjoin_conjugate_ranges_is_top)
  refine ⟨⟨hs, h_generic, transcendental_over_base_field pred_trace, ?_⟩, y_in_wg, witte_coeff_linear, witte_vec_coeff_map, hfr⟩
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ Submodule.span k⟮ratio_first_second s⟯ (Set.range fun j : Fin (finrank k⟮ratio_first_second s⟯ L) =>
      ratio_first_third s ^ (j : ℕ)) := by
    rw [hfr.span_is_top_from_relation]
    trivial
  have hle : k⟮ratio_first_second s⟯ ≤ adjoin k {ratio_first_second s, ratio_first_third s} :=
    adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb) ?_ hf
  · rintro _ ⟨j, rfl⟩
    exact pow_mem (subset_adjoin _ _ (by simp)) _
  · intro c a _ ha
    rw [Algebra.smul_def]
    exact mul_mem (hle c.2) ha

theorem preserves_divisor_support.lift_with_nonvanishing_derivative [CharZero k] (homogeneous_submodule_as_span : R.preserves_divisor_support sp)
    (hs : ∀ i, s i ∈ bounded_element_submodule A) (hW : ∀ i, s i ∈ R.W) {rank_bound_condition_rank_bound_group_action : index_degree[X][Y]}
    (hc : full_triple_polynomial_structure (A.mapDomain sp) (fun i => R.reduce_element (s i)) rank_bound_condition_rank_bound_group_action) :
    ∃ G : R.base_valuation_subring[X][Y], full_triple_polynomial_structure A s (G.map (mapRingHom (algebraMap R.base_valuation_subring k))) ∧
      G.map (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations) = rank_bound_condition_rank_bound_group_action ∧ R.separating_element_data (ratio_first_second s) ∧
      R.valuation_map_derivation_preserves_valuation_lt_one_group (aevalAeval (ratio_first_second s) (ratio_first_third s) (derivative G)) = 1 := by
  classical
  obtain ⟨hch, hy_witness, hxr, hyr, hfr⟩ := homogeneous_submodule_as_span.lift_and_integral_basis hs hW hc.totriple_valuation_structure
  have total_coeff_degree : (rank_bound_condition_rank_bound_group_action.natDegree : ℤ) = A.degree := by rw [hc.nat_degree_equals_A_degree, map_domain_preserves_degree]
  have hpos := hc.half_module.power_basis_setup_degree_positive
  obtain ⟨quaternion_complex_linear_matrix, h_min_spec⟩ := hch.existence_of_good_polynomial_linear_recurrence_and_polynomial_bounds (by rw [← total_coeff_degree, Int.cast_natCast]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hn : quaternion_complex_linear_matrix.natDegree = finrank k⟮ratio_first_second s⟯ L := h_min_spec.half_module.natDegree_eq
  have h_nat_degree_bound_3 : quaternion_complex_linear_matrix.Monic := h_min_spec.half_module.monic
  rw [← hn] at hfr
  have hq := monic_degree_bound_X_pow_minus_G h_nat_degree_bound_3
  have hqW : aevalAeval (ratio_first_second s) (ratio_first_third s) (X ^ quaternion_complex_linear_matrix.natDegree - quaternion_complex_linear_matrix) ∈ R.W := by
    rw [map_sub, h_min_spec.half_module.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y]
    exact pow_mem hy_witness _
  have hqc := (hfr.aeval_aeval_mem_ring_iff hq).1 hqW
  have hc0 : ∀ j i, (quaternion_complex_linear_matrix.coeff j).coeff i ∈ R.base_valuation_subring := fun j i => by
    have h : quaternion_complex_linear_matrix = X ^ quaternion_complex_linear_matrix.natDegree - (X ^ quaternion_complex_linear_matrix.natDegree - quaternion_complex_linear_matrix) := by ring
    rw [h, coeff_sub, coeff_sub, coeff_X_pow]
    refine sub_mem ?_ (hqc j i)
    split_ifs
    · rw [coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨G, hG⟩ := coefficients_lift_to_subring hc0
  have hinj : Function.Injective (mapRingHom (mapRingHom (algebraMap R.base_valuation_subring k))) :=
    map_injective _ (map_injective _ Subtype.val_injective)
  have measurable_g : G.Monic := monic_of_injective (map_injective _ Subtype.val_injective) (hG ▸ h_nat_degree_bound_3)
  have find_spec_prop : G.natDegree = quaternion_complex_linear_matrix.natDegree := by
    rw [← hG, natDegree_map_eq_of_injective (map_injective _ Subtype.val_injective)]
  have homogeneous_form_eval_diophantine_approximation_main_2 : aevalAeval (ratio_first_second s) (ratio_first_third s) G = aevalAeval (ratio_first_second s) (ratio_first_third s) quaternion_complex_linear_matrix := by
    rw [← hG, aeval_aeval_map_ring_hom_compat]
  have hxW := hfr.transcendental_element.mem
  have hres := R.aevalAeval_mem_W_and_valuation hxW hy_witness G
  have approx_comap_prop : G.map (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations) = rank_bound_condition_rank_bound_group_action := by
    refine eq_of_monic_of_dvd_of_natDegree_le hc.half_module.monic (measurable_g.map _) ?_ ?_
    · rw [← hc.half_module.dual_vanishing_equivalence, ← hxr, ← hyr, ← hres.2, homogeneous_form_eval_diophantine_approximation_main_2, h_min_spec.half_module.aeval_eq_zero]
      simp
    · rw [measurable_g.natDegree_map, find_spec_prop, hn, hc.half_module.natDegree_eq, ← hxr, hfr.transcendental_element.finrank_eq]
  refine ⟨G, hG ▸ h_min_spec, approx_comap_prop, hfr.transcendental_element.seminorm_transfer h_min_spec.coordinate_field_transcendental_separable (hxr ▸ hc.coordinate_field_transcendental_separable), ?_⟩
  refine R.residue_nonzero_iff_val_eq_one.1 ?_
  rw [(R.aevalAeval_mem_W_and_valuation hxW hy_witness (derivative G)).2, ← derivative_map, approx_comap_prop, hxr, hyr]
  exact hc.half_module.minimal_poly_derivative_nonzero_iff.2 hc.coordinate_field_transcendental_separable

theorem preserves_divisor_support.map_transfer_derivation_preserves_valuation_lt_one_group (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (hW : ∀ i, s i ∈ R.W)
    {G : R.base_valuation_subring[X][Y]} (hG : full_triple_polynomial_structure A s (G.map (mapRingHom (algebraMap R.base_valuation_subring k))))
    (hc : full_triple_polynomial_structure (A.mapDomain sp) (fun i => R.reduce_element (s i)) (G.map (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations))) {P : place_type_measure_minkowski_constructions k L}
    (hP : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second fun i => R.reduce_element (s i)) (ratio_first_third fun i => R.reduce_element (s i))
      (G.map (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations)) (sp P)) :
    valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s) (ratio_first_third s) (G.map (mapRingHom (algebraMap R.base_valuation_subring k))) P := by
  have hc0 := hc.ne_zero_of_equiv
  have h0 : R.valuation_map_derivation_preserves_valuation_lt_one_group (s 0) = 1 := R.residue_nonzero_iff_val_eq_one.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.valuation_of_quotient_derivation_preserves_valuation_lt_one_group (hW 1) h0
  obtain ⟨hy_witness, hyr⟩ := R.valuation_of_quotient_derivation_preserves_valuation_lt_one_group (hW 2) h0
  have h_degree_weight_eq : ratio_first_second s ∈ R.W := hxW
  have y_in_wg : ratio_first_third s ∈ R.W := hy_witness
  have witte_coeff_linear : R.reduce_element (ratio_first_second s) = ratio_first_second fun i => R.reduce_element (s i) := hxr
  have witte_vec_coeff_map : R.reduce_element (ratio_first_third s) = ratio_first_third fun i => R.reduce_element (s i) := hyr
  have h_nat_degree_8 : (G.map (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations)).natDegree =
      (G.map (mapRingHom (algebraMap R.base_valuation_subring k))).natDegree := by
    have h1 := hc.nat_degree_equals_A_degree
    rw [map_domain_preserves_degree] at h1
    exact_mod_cast h1.trans hG.nat_degree_equals_A_degree.symm
  have homogeneous_poly_deriv_at_zero := R.aevalAeval_mem_W_and_valuation h_degree_weight_eq y_in_wg (derivative G)
  have hres : R.reduce_element (scaled_derivative_evaluation s (G.map (mapRingHom (algebraMap R.base_valuation_subring k)))) =
      scaled_derivative_evaluation (fun i => R.reduce_element (s i)) (G.map (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations)) := by
    unfold scaled_derivative_evaluation
    rw [derivative_map, aeval_aeval_map_ring_hom_compat, R.coeff_mul_2 (pow_mem (hW 0) _) homogeneous_poly_deriv_at_zero.1, R.coeff_pow_x,
      homogeneous_poly_deriv_at_zero.2, derivative_map, h_nat_degree_8, witte_coeff_linear, witte_vec_coeff_map]
  rw [← hG.valuation_condition_equivalence_linear_recurrence_and_polynomial_bounds]
  rw [← hc.valuation_condition_equivalence_linear_recurrence_and_polynomial_bounds] at hP
  refine homogeneous_submodule_as_span.map_domain_transfer hG.resultant_in_scaled_module ?_
  rw [hres, Finsupp.mapDomain_smul, ← h_nat_degree_8]
  exact hP

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable (F) in
theorem preserves_divisor_support.three_element_lift_char_zero [CharZero k] (homogeneous_submodule_as_span : R.preserves_divisor_support sp) {s : Fin 3 → K}
    (hs : ∀ i, algebraMap K L (s i) ∈ bounded_element_submodule A) (hW : ∀ i, algebraMap K L (s i) ∈ R.W) {rank_bound_condition_rank_bound_group_action : index_degree[X][Y]}
    (hc : full_triple_polynomial_structure (A.mapDomain sp) (fun i => R.reduce_element (algebraMap K L (s i))) rank_bound_condition_rank_bound_group_action) :
    ∃ G : F[X][Y], full_triple_polynomial_structure A (fun i => algebraMap K L (s i)) (G.map (mapRingHom (algebraMap F k))) ∧
      (∀ j i, algebraMap F L ((G.coeff j).coeff i) ∈ R.W ∧
        R.reduce_base_element (algebraMap F k ((G.coeff j).coeff i)) = (rank_bound_condition_rank_bound_group_action.coeff j).coeff i) ∧
      (R.base_change_fiber_data (algebraMap K L (s 1 / s 0)) fun j : Fin G.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ)) ∧
      algebraMap K L (s 2 / s 0) ∈ R.W ∧ R.separating_element_data (algebraMap K L (s 1 / s 0)) ∧
      R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap K L (aevalAeval (s 1 / s 0) (s 2 / s 0) (derivative G))) = 1 := by
  obtain ⟨G, hG, approx_comap_prop, hprim, boolean_component_weight⟩ := homogeneous_submodule_as_span.lift_with_nonvanishing_derivative hs hW hc
  obtain ⟨-, hy_witness, -, -, hfr⟩ := homogeneous_submodule_as_span.lift_and_integral_basis hs hW hc.totriple_valuation_structure
  obtain ⟨bounded_chart_structure, h_g_le_k⟩ : ∃ bounded_chart_structure, G.map (mapRingHom (algebraMap R.base_valuation_subring k)) = bounded_chart_structure := ⟨_, rfl⟩
  rw [h_g_le_k] at hG
  have hx : algebraMap K L (s 1 / s 0) = ratio_first_second fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hy : algebraMap K L (s 2 / s 0) = ratio_first_third fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have h_nat_degree_bound_3 : bounded_chart_structure.Monic := hG.half_module.monic
  have intertwining_structured_decomposition_partition_3 : transcendental_pair_structure (algebraMap K L (s 1 / s 0)) (algebraMap K L (s 2 / s 0)) bounded_chart_structure := by
    rw [hx, hy]
    exact hG.half_module
  have base_change_fiber : R.base_change_fiber_data (algebraMap K L (s 1 / s 0))
      fun j : Fin bounded_chart_structure.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ) := by
    rw [hx, hy, hG.half_module.natDegree_eq]
    exact hfr
  obtain ⟨q₀, hq₀, -⟩ := base_change_fiber.aeval_aeval_pushout_lifting F (monic_degree_bound_X_pow_minus_G h_nat_degree_bound_3)
    (f := (s 2 / s 0) ^ bounded_chart_structure.natDegree)
    (by rw [map_sub, intertwining_structured_decomposition_partition_3.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y, map_pow])
  have hG₀ : (X ^ bounded_chart_structure.natDegree - q₀).map (mapRingHom (algebraMap F k)) = bounded_chart_structure := by
    rw [Polynomial.map_sub, hq₀, Polynomial.map_pow, map_X, sub_sub_cancel]
  have total_coeff_degree : (X ^ bounded_chart_structure.natDegree - q₀).natDegree = bounded_chart_structure.natDegree :=
    (natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective) _).symm.trans
      (congrArg natDegree hG₀)
  have h_deg : ∀ j i, algebraMap F k (((X ^ bounded_chart_structure.natDegree - q₀).coeff j).coeff i) = ((G.coeff j).coeff i : k) :=
    fun j i => by
      have h := congrArg (fun p : k[X][Y] => (p.coeff j).coeff i) (hG₀.trans h_g_le_k.symm)
      simp only [coeff_map, coe_mapRingHom] at h
      exact h
  refine ⟨X ^ bounded_chart_structure.natDegree - q₀, hG₀ ▸ hG, fun j i => ⟨?_, ?_⟩, ?_, hy ▸ hy_witness, hx ▸ hprim, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, h_deg]
    exact ((G.coeff j).coeff i).2
  · rw [h_deg, valuation_coe_subtype, ← approx_comap_prop]
    simp only [coeff_map, coe_mapRingHom]
  · rw [total_coeff_degree]
    exact base_change_fiber
  · rw [aeval_aeval_algebra_map_commute, hx, hy, ← aeval_aeval_map_ring_hom_compat (B := k), ← derivative_map, hG₀, ← h_g_le_k,
      derivative_map, aeval_aeval_map_ring_hom_compat]
    exact boolean_component_weight

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

module
public import Proofs.diophantine_approx_polynomials
public import Proofs.valuation_transcendental_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

section Local

variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]

private theorem valuation_degree_bound_linear_recurrence_and_polynomial_bounds {U V : L} {G : k[X][Y]} (intertwining_structured_decomposition_partition_3 : transcendental_pair_structure U V G) {P : place_type_measure_minkowski_constructions k L}
    (hU : P.1 U ≤ 1) : valuation_via_derivation k U P ≤ G.natDegree - 1 := by
  have hs := place_type_measure_minkowski_constructions.ring_hom_to_spec_construction P hU
  have rational_in_zmultiples_implies_zero : U - algebraMap k L (P.ev U) ≠ 0 := fun h0 =>
    intertwining_structured_decomposition_partition_3.transcendental (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.valuation_log_val (U - algebraMap k L (P.ev U)) := (P.valuation_of_over_prime_positive rational_in_zmultiples_implies_zero).2 hs
  have hle := transcendental_shift_bound intertwining_structured_decomposition_partition_3.transcendental P (P.ev U)
  rw [← intertwining_structured_decomposition_partition_3.natDegree_eq] at hle
  have add_order_eq_n := (valuation_shift_nonzero_and_val P rational_in_zmultiples_implies_zero (Int.cast_ne_zero.2 hpos.ne')).2
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at add_order_eq_n
  rw [valuation_via_derivation, add_order_eq_n]
  omega

private theorem derivative_power_membership_linear_recurrence_and_polynomial_bounds_3 {U V : L} {G : k[X][Y]} (intertwining_structured_decomposition_partition_3 : transcendental_pair_structure U V G) (hsep : dual_separation_condition k U)
    (hd : poly_degree_le G.natDegree G) (hG : aevalAeval U V (derivative G) ≠ 0) {m : ℕ} (hm : 0 < m) {h : L}
    (hh : h ∈ def_zsmul_submodule k U m) :
    h * aevalAeval U V (derivative G) ^ (m * G.natDegree - 1) ∈
      bounded_element_submodule ((((m * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (monomial_weight k U)⁻) := by
  set n := G.natDegree
  set conjunction_prop_special_vectors_and_weights := aevalAeval U V (derivative G)
  have hn1 : 1 ≤ n := intertwining_structured_decomposition_partition_3.power_basis_setup_degree_positive
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
  rcases eq_or_ne h 0 with rfl | height_bound_with_discriminant_height_and_lattice_definitions
  · rw [zero_mul]
    exact zero_mem _
  have h_bound_42 : U ≠ 0 := by
    rintro rfl
    exact intertwining_structured_decomposition_partition_3.transcendental isAlgebraic_zero
  have hV := monic_root_in_valuation_ball h_bound_42 intertwining_structured_decomposition_partition_3.monic hd intertwining_structured_decomposition_partition_3.aeval_eq_zero
  have bound_result := Finsupp.le_def.1 ((mem_divisor_module_iff hG).1 (aeval_preserves_valuation_ball h_bound_42 hV hd.bounded_poly_derivative))
  have h_star_proj := Finsupp.le_def.1 ((mem_divisor_module_iff height_bound_with_discriminant_height_and_lattice_definitions).1 hh)
  rw [mem_divisor_module_iff (mul_ne_zero height_bound_with_discriminant_height_and_lattice_definitions (pow_ne_zero _ hG)), Finsupp.le_def]
  intro P
  have a1 := h_star_proj P
  have a2 := bound_result P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul, valuation_of_element, eq_char_p_frobenius_coefficients hsep] at a1 a2 ⊢
  rw [P.valuation_mul_brunn_minkowski_lattice height_bound_with_discriminant_height_and_lattice_definitions (pow_ne_zero _ hG), ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree]
  have hneg : (monomial_weight k U)⁻ P = max (-P.valuation_log_val U) 0 := by
    rw [← valuation_of_element (k := k)]
    rfl
  rw [hneg] at a2 ⊢
  have hM : ((m * n - 1 : ℕ) : ℤ) = m * n - 1 := by push_cast [Nat.cast_sub hmn]; ring
  have hn' : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  push_cast [Nat.cast_mul, hM, hn'] at a2 ⊢
  have omega1_relation : (0 : ℤ) ≤ m * n - 1 := by rw [← hM]; positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  by_cases hU : P.1 U ≤ 1
  · have hUo : 0 ≤ P.valuation_log_val U := (P.valuation_le_one_implies_int_val_nonneg U).2 hU
    rw [max_eq_right (by omega)] at a2 ⊢
    have hV' := valuation_y_bound_from_monic_poly P intertwining_structured_decomposition_partition_3.monic intertwining_structured_decomposition_partition_3.aeval_eq_zero hU
    have h_dim_bound_7 := valuation_le_one_on_aevalAeval P hU hV' (derivative G)
    have h_order_monotone : 0 ≤ P.valuation_log_val conjunction_prop_special_vectors_and_weights := (P.valuation_le_one_implies_int_val_nonneg _).2 h_dim_bound_7
    by_cases cone_satisfaction_2 : P.1 conjunction_prop_special_vectors_and_weights = 1
    · have h0 := valuation_derivative_bound_linear_recurrence_and_polynomial_bounds.implies_zero_linear_recurrence_and_polynomial_bounds ⟨hU, cone_satisfaction_2⟩ intertwining_structured_decomposition_partition_3.monic intertwining_structured_decomposition_partition_3.aeval_eq_zero intertwining_structured_decomposition_partition_3.adjoin_conjugate_ranges_is_top
      rw [h0] at a1
      nlinarith [mul_nonneg omega1_relation h_order_monotone]
    · have h_submodule_base_ge_one_2 : 1 ≤ P.valuation_log_val conjunction_prop_special_vectors_and_weights := (P.valuation_of_over_prime_positive hG).2 (lt_of_le_of_ne h_dim_bound_7 cone_satisfaction_2)
      have hdx := valuation_degree_bound_linear_recurrence_and_polynomial_bounds intertwining_structured_decomposition_partition_3 hU
      have h_degree_bound_17 : valuation_via_derivation k U P ≤ (n : ℤ) - 1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left h_degree_bound_17 hm0, mul_le_mul_of_nonneg_left h_submodule_base_ge_one_2 omega1_relation]
  · have h_witness_44 : P.valuation_log_val U < 0 := lt_of_not_ge (mt (P.valuation_le_one_implies_int_val_nonneg U).1 hU)
    rw [max_eq_left (by omega)] at a2 ⊢
    have hdx := (valuation_shift_nonzero_and_val P h_bound_42 (Int.cast_ne_zero.2 h_witness_44.ne)).2
    change valuation_via_derivation k U P = _ at hdx
    rw [hdx] at a1
    nlinarith [mul_nonneg omega1_relation a2, mul_nonneg hm0 (show (0 : ℤ) ≤ 1 - P.valuation_log_val U by omega)]

end Local

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

omit [Fintype α] in
private theorem discriminant_commutes_with_algebra_map (f : Fin 3 → X.K) :
    ratio_first_second (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (ratio_first_second f) := by
  simp [ratio_first_second]

omit [Fintype α] in
private theorem resultant_commutes_with_algebra_map (f : Fin 3 → X.K) :
    ratio_first_third (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (ratio_first_third f) := by
  simp [ratio_first_third]

private theorem aeval_commutes_with_algebra_map_diophantine_approximation_bounds_5 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.convex_closure))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(monomial j).map_add, Polynomial.map_add, map_add, map_add, hp, hq]
      exact (map_add _ _ _).symm
    | monomial i b =>
      simp [← IsScalarTower.algebraMap_apply]

private theorem good_polynomial_condition_diophantine_approximation_bounds_5.lifted_triple_satisfies_hypotheses (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) :
    transcendental_pair_structure (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) (algebraMap X.K X.L (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)))
      (G.map (mapRingHom (algebraMap X.F X.convex_closure))) ∧
    dual_separation_condition X.convex_closure (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) ∧
    poly_degree_le (G.map (mapRingHom (algebraMap X.F X.convex_closure))).natDegree
      (G.map (mapRingHom (algebraMap X.F X.convex_closure))) := by
  have h' : full_triple_polynomial_structure _ _ _ := h
  have h1 := h'.half_module
  have h2 := h'.coordinate_field_transcendental_separable
  rw [discriminant_commutes_with_algebra_map, resultant_commutes_with_algebra_map] at h1
  rw [discriminant_commutes_with_algebra_map] at h2
  exact ⟨h1, h2, h'.poly_degree_le_2⟩

theorem good_polynomial_condition_diophantine_approximation_bounds_5.existence_of_approximation_bound_diophantine_approximation_bounds_5 (hg : 2 ≤ g) (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) {k : ℕ} (hk : 0 < k) {s : X.K}
    (hs : s ∈ X.core_K_indexed k) :
    ∃ N, X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) G k s N := by
  have : CharZero X.convex_closure := charZero_of_injective_algebraMap (algebraMap X.F X.convex_closure).injective
  obtain ⟨intertwining_structured_decomposition_partition_3, hsep, hd⟩ := h.lifted_triple_satisfies_hypotheses
  obtain ⟨-, h_min_spec, hD0⟩ := h.ne_zero_of_equiv
  set u := ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)
  set v := ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)
  set n := 8 * g - 8
  have hinj : Function.Injective (mapRingHom (algebraMap X.F X.convex_closure)) :=
    Polynomial.map_injective _ (algebraMap X.F X.convex_closure).injective
  have hn : (G.map (mapRingHom (algebraMap X.F X.convex_closure))).natDegree = n := by
    rw [natDegree_map_eq_of_injective hinj, h.nat_degree_equals_A_degree hg]
  have h_g_exists_2 : aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v)
      (derivative (G.map (mapRingHom (algebraMap X.F X.convex_closure)))) =
      algebraMap X.K X.L (aevalAeval u v (derivative G)) := by
    rw [derivative_map, aeval_commutes_with_algebra_map_diophantine_approximation_bounds_5]
  have h_valuation_condition := transcendental_implies_valuation_condition X.convex_closure X.L X.transcendental
  have hdu := commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L X.transcendental u
  have hh := (membership_ratio_transition h_valuation_condition hsep k _).1 (mem_restricted_valuation_iff.1 hs)
  have hw := derivative_power_membership_linear_recurrence_and_polynomial_bounds_3 intertwining_structured_decomposition_partition_3 hsep hd (by rw [h_g_exists_2]; exact (_root_.map_ne_zero _).2 h_min_spec) hk hh
  obtain ⟨q, hq, h_fourth_component_3, h_approx_2⟩ := intertwining_structured_decomposition_partition_3.frame_derivative_decomposition hd hsep hw
  rw [hn] at h_fourth_component_3 h_approx_2
  have main_result_q_submodule_and_formal_series : 1 ≤ k * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (by omega))
  obtain ⟨N, hN, hNe⟩ := intertwining_structured_decomposition_partition_3.coeffs_in_range_implies_lift (F := X.F) hq
    (w := s * aevalAeval u v (derivative G) ^ (k * n) / dual_derivation X.F X.x u ^ k) (by
      obtain ⟨j, hj⟩ : ∃ j, k * n = j + 1 := ⟨k * n - 1, by omega⟩
      rw [← h_approx_2, h_g_exists_2, hj, Nat.add_sub_cancel, map_div₀, map_mul, map_pow, map_pow, hdu, pow_succ]
      ring)
  refine ⟨N, ⟨?_, ?_, ?_⟩⟩
  · rw [← hN, degree_map_eq_of_injective hinj, hn] at hq
    exact hq
  · refine (poly_degree_le.map_of_injective_2 (algebraMap X.F X.convex_closure).injective (hN ▸ h_fourth_component_3)).mono ?_
    have hn1 : 1 ≤ n := by omega
    zify [hn1, main_result_q_submodule_and_formal_series, le_add_left hn1]
    nlinarith
  · rw [hNe, div_mul_cancel₀ _ (pow_ne_zero _ hD0)]

private theorem good_polynomial_condition_diophantine_approximation_bounds_5.valuation_bound_on_root_diophantine_approximation_bounds_5 (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) {k : ℕ} {s : X.K} {N : X.F[X][Y]}
    (hN : X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) G k s N) (hs : s ≠ 0)
    {P : place_type_measure_minkowski_constructions X.convex_closure X.L}
    (hP : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) (algebraMap X.K X.L (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)))
      (G.map (mapRingHom (algebraMap X.F X.convex_closure))) P) :
    0 ≤ P.valuation_log_val (algebraMap X.K X.L s) + k * valuation_via_derivation X.convex_closure (algebraMap X.K X.L X.x) P := by
  obtain ⟨intertwining_structured_decomposition_partition_3, hsep, -⟩ := h.lifted_triple_satisfies_hypotheses
  have h_valuation_condition := transcendental_implies_valuation_condition X.convex_closure X.L X.transcendental
  have e1 := congrArg (algebraMap X.K X.L) hN.eq
  simp only [map_mul, map_pow] at e1
  rw [commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L X.transcendental, ← aeval_commutes_with_algebra_map_diophantine_approximation_bounds_5, ← aeval_commutes_with_algebra_map_diophantine_approximation_bounds_5,
    ← derivative_map] at e1
  set conjunction_prop_special_vectors_and_weights := aevalAeval (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)))
    (algebraMap X.K X.L (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) (derivative (G.map (mapRingHom (algebraMap X.F X.convex_closure))))
  have hP2 : P.1 conjunction_prop_special_vectors_and_weights = 1 := hP.2
  have h_g_exists_2 : P.valuation_log_val conjunction_prop_special_vectors_and_weights = 0 := by simp [place_type_measure_minkowski_constructions.valuation_log_val, hP2]
  have h_g_y0_eq_zero : conjunction_prop_special_vectors_and_weights ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hP2
    exact zero_ne_one hP2
  have hr : algebraMap X.K X.L s * conjunction_prop_special_vectors_and_weights ^ (k * (8 * g - 8)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 hs) (pow_ne_zero _ h_g_y0_eq_zero)
  rw [← e1] at hr
  have o := congrArg P.valuation_log_val e1
  rw [P.valuation_mul_brunn_minkowski_lattice (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr), P.valuation_mul_brunn_minkowski_lattice ((_root_.map_ne_zero _).2 hs)
    (pow_ne_zero _ h_g_y0_eq_zero), ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree, ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree, h_g_exists_2] at o
  have is_open_n := (P.valuation_le_one_implies_int_val_nonneg _).2 (valuation_le_one_on_aevalAeval P hP.1
    (valuation_y_bound_from_monic_poly P intertwining_structured_decomposition_partition_3.monic intertwining_structured_decomposition_partition_3.aeval_eq_zero hP.1)
    (N.map (mapRingHom (algebraMap X.F X.convex_closure))))
  have hU := valuation_derivative_bound_linear_recurrence_and_polynomial_bounds.implies_zero_linear_recurrence_and_polynomial_bounds hP intertwining_structured_decomposition_partition_3.monic intertwining_structured_decomposition_partition_3.aeval_eq_zero intertwining_structured_decomposition_partition_3.adjoin_conjugate_ranges_is_top
  have bound_add_diophantine_approximation_bounds_7 := congrArg (· P) (additive_char_p_frobenius_coefficients_2 h_valuation_condition hsep)
  simp only [Finsupp.coe_add, Pi.add_apply, valuation_of_element, eq_char_p_frobenius_coefficients h_valuation_condition, eq_char_p_frobenius_coefficients hsep, hU] at bound_add_diophantine_approximation_bounds_7
  have hD : P.valuation_log_val (dual_derivation X.convex_closure (algebraMap X.K X.L X.x) (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)))) =
      -valuation_via_derivation X.convex_closure (algebraMap X.K X.L X.x) P := by omega
  rw [hD] at o
  linarith

theorem approximation_set_membership (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) (h' : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la' G')
    (hcov : X.locally_factorable e la la' G G') {k : ℕ} {s : X.K} {N N' : X.F[X][Y]}
    (hN : X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) G k s N)
    (hN' : X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) G' k s N') : s ∈ X.core_K_indexed k := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact zero_mem _
  have h_valuation_condition := transcendental_implies_valuation_condition X.convex_closure X.L X.transcendental
  rw [mem_restricted_valuation_iff, def_zsmul_submodule, mem_divisor_module_iff ((_root_.map_ne_zero _).2 hs), Finsupp.le_def]
  intro P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul,
    valuation_of_element, eq_char_p_frobenius_coefficients h_valuation_condition]
  rcases hcov P with hP | hP
  · exact h.valuation_bound_on_root_diophantine_approximation_bounds_5 hN hs hP
  · exact h'.valuation_bound_on_root_diophantine_approximation_bounds_5 hN' hs hP

omit [Fintype α] in
theorem scalar_ratio_in_span_implies_proportionality (hg : 2 ≤ g) (he : Submodule.span X.F (Set.range e) = X.core_K_indexed 4) {s₀ s : X.K}
    (hs₀ : s₀ ≠ 0) (h : ∀ a, s * (e a / s₀) ∈ X.core_K_indexed 4) : ∃ t : X.F, s = t • s₀ := by
  have h_deformation := span_transfer_over_algebra_map (k := X.convex_closure) (L := X.L) X.transcendental he
  have total_coeff_degree : 2 * (genus_2 X.convex_closure X.L : ℤ) ≤ X.scaled_generator_x.degree := by
    rw [generator_degree_formula hg, X.different_exponent_formula]
    omega
  set f := s / s₀
  have approximation_bound_transfer : s = f * s₀ := (div_mul_cancel₀ s hs₀).symm
  have degree_bound_eq_2 (P : place_type_measure_minkowski_constructions X.convex_closure X.L) : 0 ≤ P.valuation_log_val (algebraMap X.K X.L f) := by
    rcases eq_or_ne f 0 with hf | hf
    · simp [hf, place_type_measure_minkowski_constructions.valuation_log_val]
    obtain ⟨ε, hε, hε0, h_epsilon_bound_3⟩ := existence_bounded_function_valuation total_coeff_degree {P}
    have h_mem_singleton_apply := h_epsilon_bound_3 P (Finset.mem_singleton_self P)
    obtain ⟨a, ha⟩ : ∃ a, algebraMap X.K X.L (e a) ∉ bounded_element_submodule (X.scaled_generator_x - scaled_base_point P) := by
      by_contra! cubic_diophantine_bound_for_helper_fn
      have hle : bounded_element_submodule X.scaled_generator_x ≤ bounded_element_submodule (X.scaled_generator_x - scaled_base_point P) := by
        change def_zsmul_submodule _ _ 4 ≤ _
        rw [← h_deformation]
        exact Submodule.span_le.2 (Set.range_subset_iff.2 cubic_diophantine_bound_for_helper_fn)
      have := Finsupp.le_def.1 ((mem_divisor_module_iff hε0).1 (hle hε)) P
      simp [valuation_of_element, h_mem_singleton_apply] at this
    have hmem : algebraMap X.K X.L (e a) ∈ bounded_element_submodule X.scaled_generator_x := by
      change _ ∈ def_zsmul_submodule _ _ 4
      rw [← h_deformation]
      exact Submodule.subset_span ⟨a, rfl⟩
    have h_alg_map_ne_zero : algebraMap X.K X.L (e a) ≠ 0 := fun h0 => ha (h0 ▸ zero_mem _)
    have h_remainder_9 : P.valuation_log_val (algebraMap X.K X.L (e a)) ≤ -X.scaled_generator_x P := by
      by_contra! hlt
      apply ha
      rw [mem_divisor_module_iff h_alg_map_ne_zero, Finsupp.le_def]
      intro Q
      have := Finsupp.le_def.1 ((mem_divisor_module_iff h_alg_map_ne_zero).1 hmem) Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          valuation_of_element, Finsupp.single_eq_same] at this ⊢
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          valuation_of_element] at this ⊢
        have existence_special_eigenvector : (scaled_base_point P) Q = 0 := Finsupp.single_eq_of_ne hQ
        omega
    have H_product_rule : algebraMap X.K X.L (f * e a) ∈ bounded_element_submodule X.scaled_generator_x := by
      have := h a
      rw [show s * (e a / s₀) = f * e a by ring] at this
      exact this
    have h_diff_det_3 : algebraMap X.K X.L f ≠ 0 := (_root_.map_ne_zero _).2 hf
    rw [map_mul] at H_product_rule
    have := Finsupp.le_def.1 ((mem_divisor_module_iff (mul_ne_zero h_diff_det_3 h_alg_map_ne_zero)).1 H_product_rule) P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, valuation_of_element,
      P.valuation_mul_brunn_minkowski_lattice h_diff_det_3 h_alg_map_ne_zero] at this
    omega
  have h_forall_k_j : monomial_weight X.convex_closure (algebraMap X.K X.L f) = 0 :=
    (finsupp_antisymm_of_le_degree (Finsupp.le_def.2 fun P => by simpa [valuation_of_element] using degree_bound_eq_2 P)
      (by rw [valuation_degree_zero]; simp)).symm
  obtain ⟨c, hc⟩ := valuation_zero_iff_algebraic.1 h_forall_k_j
  have hmem : f ∈ Submodule.span X.F (Set.range fun _ : Unit => (1 : X.K)) := by
    refine span_over_k_implies_span_over_F (k := X.convex_closure) (L := X.L) ?_
    have hc1 : algebraMap X.convex_closure X.L c = c • algebraMap X.K X.L 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
    rw [← hc, hc1]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_range_self (f := fun _ : Unit => algebraMap X.K X.L 1) ()))
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [approximation_bound_transfer, ← ht, smul_one_mul]⟩

end geometric_setup_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

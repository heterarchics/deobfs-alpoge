module
public import Proofs.transcendental_frame_evaluation
public import Proofs.resultant_coprime_bound
public import Proofs.coprime_monic_polynomial_lift
public import Proofs.subring_coefficient_lift

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (basis_count_formula s.σ.g d) → X.K} (C : global_covering_structure la X e) {J : ℝ}
  (he : X.generating_condition_with_local J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem pair_property_holds_perturbed_var_map_bounds : C.structure_place_reduction_conditions (C.pair l).1 (C.pair l).2 hl := by
  classical
  obtain ⟨e', rank_bound_condition_rank_bound_group_action, monic_family_witness, coroot_commutes_with_other_e, hA, hB, h_move_eq_2⟩ := C.submodule_family_from_aux l hl
  have valuation_module := C.distance_is_little_o he hl (C.pair l).1 coroot_commutes_with_other_e hA
  have growth_factor_expr := C.distance_is_little_o he hl (C.pair l).2 coroot_commutes_with_other_e hB
  set A := (C.pair l).1
  set B := (C.pair l).2
  set R := (X.place l hl).reduction
  set n := s.σ.degree_param_map_ring_hom_group
  set bound_g_plus_n_squared := dual_derivation X.F X.x (X.place l hl).coord
  have h_remainder_10 : ∀ a, algebraMap X.K X.L (e a / bound_g_plus_n_squared ^ 4) ∈ R.W := fun a => by
    have hmem : e a ∈ integral_span_submodule l e := ⟨Pi.single a 1, fun b => by
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb], by simp [Pi.single_apply]⟩
    rw [he.integral_span_eq l hl] at hmem
    exact hmem.mem
  have hσ : ∀ c j, algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) j / bound_g_plus_n_squared ^ 4) ∈ R.W ∧
      R.reduce_element (algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) j / bound_g_plus_n_squared ^ 4)) = triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la c) j := fun c j => by
    have e1 : algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) j / bound_g_plus_n_squared ^ 4) =
        weighted_sum_eval_linear_recurrence_and_polynomial_bounds (fun a => algebraMap X.K X.L (e a / bound_g_plus_n_squared ^ 4)) (la c j) := by
      simp only [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds, Finset.sum_div, map_sum, mul_div_assoc, map_mul, map_natCast]
    obtain ⟨h1, h2⟩ := extension_data_valuation_ring_integral_closure.valuation_preserves_construction h_remainder_10 (la c j)
    refine ⟨e1 ▸ h1, ?_⟩
    rw [e1, h2]
    exact congrArg (fun f => weighted_sum_eval_linear_recurrence_and_polynomial_bounds f (la c j)) (funext fun a => (coroot_commutes_with_other_e a).symm)
  have h_poly_coeff_nonneg : triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A) 0 ≠ 0 := hA.map_ne_zero_2.1
  have cons_le_sum_pairs : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) 0 / bound_g_plus_n_squared ^ 4)) = 1 :=
    extension_data_valuation_ring_integral_closure.coeff_ne_zero_iff_val_eq_one.1 (by rw [(hσ A 0).2]; exact h_poly_coeff_nonneg)
  have h_decode_ne_zero : bound_g_plus_n_squared ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num), div_zero, map_zero, map_zero] at cons_le_sum_pairs
    exact zero_ne_one cons_le_sum_pairs
  have h_ratio_in_oval : ∀ j, algebraMap X.K X.L (C.ratio_of_coefficients A B j) =
      algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la B) j / bound_g_plus_n_squared ^ 4) / algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) 0 / bound_g_plus_n_squared ^ 4) :=
    fun j => by rw [← map_div₀, div_div_div_cancel_right₀ (pow_ne_zero 4 h_decode_ne_zero)]; rfl
  have log_height_rational_bound : ∀ j, algebraMap X.K X.L (C.ratio_of_coefficients A B j) ∈ R.W ∧
      R.reduce_element (algebraMap X.K X.L (C.ratio_of_coefficients A B j)) = triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la B) j / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A) 0 :=
    fun j => by
      rw [h_ratio_in_oval, ← (hσ B j).2, ← (hσ A 0).2]
      exact extension_data_valuation_ring_integral_closure.valuation_of_quotient_derivation_preserves_valuation_lt_one_group (hσ B j).1 cons_le_sum_pairs
  have coord_i_le_k_sq : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap X.K X.L (C.ratio_of_coefficients A B 0)) = 1 :=
    extension_data_valuation_ring_integral_closure.coeff_ne_zero_iff_val_eq_one.1 (by rw [(log_height_rational_bound 0).2]; exact div_ne_zero hB.map_ne_zero_2.1 h_poly_coeff_nonneg)
  have h_val_lt_one_12 : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap X.K X.L (dual_derivation X.F (C.eval_at_gamma A) (C.eval_at_gamma B))) = 1 := by
    have ht : Transcendental X.F (C.eval_at_gamma A) := C.eta_is_transcendental (.inl A)
    rw [commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L ht]
    refine valuation_module.isPrimitive.norm_eq_one_under_specialization growth_factor_expr.isPrimitive.mem ?_
    rw [growth_factor_expr.witte_coeff_eq]
    exact hB.separating_polynomial_def
  have height_one_integral_cond := C.valuation_membership_property_perturbed_var_map_bounds he hl
  have find_spec_prop : (C.G A).natDegree = n := height_one_integral_cond.half_module.natDegree_eq.trans ((C.finrank_of_adjoin_eta (.inl A)).trans (mul_one _))
  have map_injective_2 : Function.Injective (mapRingHom (algebraMap R.base_valuation_subring X.convex_closure)) :=
    map_injective _ Subtype.val_injective
  obtain ⟨transfer_structure_congruence, h_ga_le_as⟩ := extension_data_valuation_ring_integral_closure.lift_polynomial_with_weight_bounds (R := R) valuation_module.coeff_mem
  obtain ⟨eventual_bound_exists, h_extra_22⟩ := extension_data_valuation_ring_integral_closure.lift_polynomial_with_weight_bounds (R := R) growth_factor_expr.coeff_mem
  have h_transfer_congruence : transfer_structure_congruence.map (mapRingHom R.ring_hom_of_val) = rank_bound_condition_rank_bound_group_action := by
    ext j i
    rw [extension_data_valuation_ring_integral_closure.lift_coefficient_compatibility h_ga_le_as, valuation_module.reduce_base_element_2]
  have h_map_eq_5 : eventual_bound_exists.map (mapRingHom R.ring_hom_of_val) = monic_family_witness := by
    ext j i
    rw [extension_data_valuation_ring_integral_closure.lift_coefficient_compatibility h_extra_22, growth_factor_expr.reduce_base_element_2]
  have h_monic : transfer_structure_congruence.Monic := monic_of_injective map_injective_2 (h_ga_le_as ▸ height_one_integral_cond.half_module.monic.map _)
  have transfer_nat_degree : transfer_structure_congruence.natDegree = n := by
    rw [← natDegree_map_eq_of_injective map_injective_2, h_ga_le_as,
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_closure).injective), find_spec_prop]
  have h_nat_degree_eq : rank_bound_condition_rank_bound_group_action.natDegree = n := by rw [← h_transfer_congruence, h_monic.natDegree_map, transfer_nat_degree]
  have h_nat_degree_eq_3 : monic_family_witness.natDegree = n := by
    have e1 := hA.nat_degree_equals_A_degree
    have e2 := hB.nat_degree_equals_A_degree
    omega
  have every_mv_polynomial_is_bounded : ∀ (c : s.σ.Γ) (Gc : R.base_valuation_subring[X][Y]) (product_triple_construction : (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation[X][Y]),
      Gc.map (mapRingHom (algebraMap R.base_valuation_subring X.convex_closure)) = (C.G c).map (mapRingHom (algebraMap X.F X.convex_closure)) →
      C.reduction_data_structure_perturbed_var_map_bounds hl c e' product_triple_construction → algebraMap X.K X.L (C.jensen_bihomomorphism c) ∈ R.W ∧
        R.reduce_element (algebraMap X.K X.L (C.jensen_bihomomorphism c)) = aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la c)))
          (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la c))) (derivative (Gc.map (mapRingHom R.ring_hom_of_val))) := by
    intro c Gc product_triple_construction h_continuous_on_4 rc
    have hd : (derivative Gc).map (mapRingHom (algebraMap R.base_valuation_subring X.convex_closure)) =
        (derivative (C.G c)).map (mapRingHom (algebraMap X.F X.convex_closure)) := by
      rw [← derivative_map, h_continuous_on_4, derivative_map]
    rw [global_covering_structure.jensen_bihomomorphism, extension_data_valuation_ring_integral_closure.aeval_aeval_map_commutes hd, ← rc.witte_coeff_eq, ← rc.witte_coeff_eq_ratio,
      derivative_map]
    exact extension_data_valuation_ring_integral_closure.aevalAeval_mem_W_and_valuation rc.isPrimitive.mem rc.eval_in_reduction_set _
  obtain ⟨h_44, h_second_4⟩ := every_mv_polynomial_is_bounded A transfer_structure_congruence rank_bound_condition_rank_bound_group_action h_ga_le_as valuation_module
  obtain ⟨h_not_in_ball, h_poly_bounded⟩ := every_mv_polynomial_is_bounded B eventual_bound_exists monic_family_witness h_extra_22 growth_factor_expr
  rw [h_transfer_congruence] at h_second_4
  rw [h_map_eq_5] at h_poly_bounded
  have hiff_2 : algebraMap X.K X.L (C.def_witt_vector_element_perturbed_var_map_bounds A B) ∈ R.W := by
    rw [global_covering_structure.def_witt_vector_element_perturbed_var_map_bounds, map_mul, map_pow]
    exact mul_mem (pow_mem (log_height_rational_bound 0).1 _) h_not_in_ball
  have nonvanishing_on_closed_ball : R.reduce_element (algebraMap X.K X.L (C.def_witt_vector_element_perturbed_var_map_bounds A B)) =
      scaled_derivative_evaluation (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la B)) monic_family_witness / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A) 0 ^ n := by
    rw [global_covering_structure.def_witt_vector_element_perturbed_var_map_bounds, map_mul, map_pow, extension_data_valuation_ring_integral_closure.coeff_mul_2 (pow_mem (log_height_rational_bound 0).1 _) h_not_in_ball,
      extension_data_valuation_ring_integral_closure.coeff_pow_x, (log_height_rational_bound 0).2, h_poly_bounded, scaled_derivative_evaluation, h_nat_degree_eq_3, div_pow]
    ring
  have hbound := C.holds_for_perturbed_var_map_bounds A B
  obtain ⟨N, h_exists_n_2, derivative_decomp_result⟩ := Frame.is_integral_over_adjoin.frame_derivative_decomposition height_one_integral_cond.half_module hbound.1
  rw [find_spec_prop] at h_exists_n_2
  have aeval_eq_prod : aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N = C.def_witt_vector_element_perturbed_var_map_bounds A B * C.jensen_bihomomorphism A := derivative_decomp_result
  have hdisc := C.resultant_coefficient_identity A B (N := N) ⟨h_exists_n_2, aeval_eq_prod⟩
  have h_cross_ratio : ∀ j i, algebraMap X.F X.L ((N.coeff j).coeff i) ∈ R.W :=
    (valuation_module.homogeneous_system_solution_existence.aeval_aeval_mem_W_algebra_map_iff h_exists_n_2).1 (by rw [aeval_eq_prod, map_mul]; exact mul_mem hiff_2 h_44)
  obtain ⟨N', hN'⟩ := extension_data_valuation_ring_integral_closure.lift_polynomial_with_weight_bounds (R := R) h_cross_ratio
  have h_scaled_deriv : scaled_derivative_evaluation (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la B)) monic_family_witness / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A) 0 ^ n *
      aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A))) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A))) (derivative rank_bound_condition_rank_bound_group_action) =
      aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A))) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A))) (N'.map (mapRingHom R.ring_hom_of_val)) := by
    have h3 : R.reduce_element (algebraMap X.K X.L (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N)) =
        aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A))) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e' (la A))) (N'.map (mapRingHom R.ring_hom_of_val)) := by
      rw [extension_data_valuation_ring_integral_closure.aeval_aeval_map_commutes hN', (extension_data_valuation_ring_integral_closure.aevalAeval_mem_W_and_valuation valuation_module.isPrimitive.mem valuation_module.eval_in_reduction_set N').2,
        valuation_module.witte_coeff_eq, valuation_module.witte_coeff_eq_ratio]
    rw [← h3, aeval_eq_prod, map_mul, extension_data_valuation_ring_integral_closure.coeff_mul_2 hiff_2 h_44, nonvanishing_on_closed_ball, h_second_4]
  have h_nat_degree_bound_2 : (N'.map (mapRingHom R.ring_hom_of_val)).natDegree ≤ n := by
    refine natDegree_map_le.trans ?_
    rw [← natDegree_map_eq_of_injective map_injective_2, hN',
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_closure).injective)]
    exact natDegree_le_of_degree_le h_exists_n_2.le
  have u_is_integral := height_one_integral_cond.element_in_set_via_relation hbound.1 hiff_2
  have coeff_in_subring : ∀ i, (((C.abbrev_bivariate_polynomial A B).coeff 0).map (algebraMap X.F X.convex_closure)).coeff i ∈ R.base_valuation_subring := fun i => by
    rw [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver _).2 (Frame.integral_extension_poly_coeff_integral u_is_integral 0 i)
  obtain ⟨c', hc', h_c_prime_exists⟩ := extension_data_valuation_ring_integral_closure.lift_polynomial_coefficients_derivation_preserves_valuation_lt_one_group (R := R) coeff_in_subring
  have hres : ∀ {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (P Q : S[X][Y]),
      (resultant P Q n n).map φ = resultant (P.map (mapRingHom φ)) (Q.map (mapRingHom φ)) n n := by
    intro S T _ _ φ P Q
    rw [resultant_map_map, coe_mapRingHom]
  have key : (-1) ^ n * c' * discriminant_resultant_linear_recurrence_and_polynomial_bounds n transfer_structure_congruence = resultant transfer_structure_congruence N' n n := by
    apply map_injective (algebraMap R.base_valuation_subring X.convex_closure) Subtype.val_injective
    rw [hres, h_ga_le_as, hN', ← hres, ← hdisc]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, hc', ← resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds,
      h_ga_le_as]
    rfl
  have disc_resultant_eq : (-1) ^ n * c'.map R.ring_hom_of_val * discriminant_resultant_linear_recurrence_and_polynomial_bounds n rank_bound_condition_rank_bound_group_action = resultant rank_bound_condition_rank_bound_group_action (N'.map (mapRingHom R.ring_hom_of_val)) n n := by
    have h := congrArg (Polynomial.map R.ring_hom_of_val) key
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, ← resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds,
      h_transfer_congruence, hres] at h
    rwa [h_transfer_congruence] at h
  obtain ⟨hc0, total_degree_bound_3, hcop⟩ := full_triple_polynomial_structure.resultant_coprime_degree_bound hA hB h_nat_degree_eq h_move_eq_2 h_nat_degree_bound_2 h_scaled_deriv disc_resultant_eq
  have hlc : ((-1) ^ n * c'.map R.ring_hom_of_val).coeff (n * n) ≠ 0 := by
    rw [← total_degree_bound_3, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hc0
  have hs_snd : R.ring_hom_of_val (c'.coeff (n * n)) ≠ 0 := by
    have e1 : ((-1 : (X.place l hl).kernel_of_derivation_degree_bound_rational_evaluation[X]) ^ n) = Polynomial.C ((-1) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [e1, coeff_C_mul, coeff_map] at hlc
    exact right_ne_zero_of_mul hlc
  have hunit := extension_data_valuation_ring_integral_closure.nonzero_implies_unit hs_snd
  have coeff_eq_3 : algebraMap X.F X.convex_closure (((C.abbrev_bivariate_polynomial A B).coeff 0).coeff (n * n)) = (c'.coeff (n * n) : X.convex_closure) := by
    have h := congrArg (fun p => p.coeff (n * n)) hc'
    simp only [coeff_map] at h
    exact h.symm
  have h_z_nonzero : (c'.coeff (n * n) : X.convex_closure) ≠ 0 := fun h =>
    hs_snd (by rw [show c'.coeff (n * n) = 0 from Subtype.ext h, map_zero])
  have h_c0_ne_zero_2 : ((C.abbrev_bivariate_polynomial A B).coeff 0).coeff (n * n) ≠ 0 := fun h => h_z_nonzero (by rw [← coeff_eq_3, h, map_zero])
  have h_coeff_nat_degree : ((C.abbrev_bivariate_polynomial A B).coeff 0).natDegree ≤ n * n := by
    have h := hbound.char_poly_coeff_degree_bound 0
    have hη : (C.build_frame (.inl A)).frame_degree = n := (C.finrank_of_adjoin_eta (.inl A)).trans (mul_one _)
    rwa [hη, Nat.sub_zero] at h
  obtain ⟨v, frame_derivative_formula⟩ : ∃ v : R.base_valuation_subring, v * c'.coeff (n * n) = 1 := ⟨_, hunit.val_inv_mul⟩
  have hm : (Polynomial.C v * c').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one (n * n) (natDegree_C_mul_le _ _ |>.trans ?_) (by rw [coeff_C_mul, frame_derivative_formula])
    rw [h_c_prime_exists]
    exact natDegree_map_le.trans h_coeff_nat_degree
  refine ⟨⟨?_, natDegree_C_mul_le _ _ |>.trans h_coeff_nat_degree⟩, ⟨Polynomial.C v * c', discriminant_resultant_linear_recurrence_and_polynomial_bounds n transfer_structure_congruence, hm, ?_, ?_, ?_⟩,
    fun j => (log_height_rational_bound j).1, coord_i_le_k_sq, h_val_lt_one_12⟩
  · show (Polynomial.C (((C.abbrev_bivariate_polynomial A B).coeff 0).coeff (n * n))⁻¹ * (C.abbrev_bivariate_polynomial A B).coeff 0).coeff (n * n) = 1
    rw [coeff_C_mul, inv_mul_cancel₀ h_c0_ne_zero_2]
  · refine coprime_lifts_from_residue_field_for_monic_polys R.ring_hom_of_val (fun a ha => extension_data_valuation_ring_integral_closure.nonzero_implies_unit ha) hm ?_
    rw [Polynomial.map_mul, map_C, ← resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds, h_transfer_congruence]
    have hu' : IsUnit (R.ring_hom_of_val v) := IsUnit.of_mul_eq_one _ (by rw [← map_mul, frame_derivative_formula, map_one])
    rw [isCoprime_mul_unit_left_left (isUnit_C.2 hu')]
    exact hcop.of_mul_left_right
  · show (Polynomial.C v * c').map _ =
      (Polynomial.C (((C.abbrev_bivariate_polynomial A B).coeff 0).coeff (n * n))⁻¹ * (C.abbrev_bivariate_polynomial A B).coeff 0).map _
    rw [Polynomial.map_mul, map_C, hc', Polynomial.map_mul, map_C, map_inv₀, coeff_eq_3]
    congr 2
    refine eq_inv_of_mul_eq_one_left ?_
    exact congrArg Subtype.val frame_derivative_formula
  · rw [← resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds, h_ga_le_as, resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds]

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

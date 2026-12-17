import Proofs.number_field_degree
import Proofs.iterated_composition_bound

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.Z
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z.OpSubgroupStructure MvPolynomial
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal proportional_entries_from)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)
theorem iterate_valuation_inequality {F : ℕ → ℕ} (g : fast_growing_structure F) (R : ℕ) : one_le_pow_2 (iterate_99 F) (F R) ≤ one_le_pow_2 (iterate_99 (iterate_99 F)) R := by
  have g1 := N.g_implies_g_iterated g
  have a : F R ≤ iterate_99 F R := iterate_monotone_in_steps g (j := 1) (by omega) R
  have b : iterate_99 F (F R) < iterate_99 (iterate_99 F) R := ((lt_ack_right 6 _).trans_le ((Function.iterate_one (ack 6) ▸ iterate_bound_by_F_independence_tower g1 (j := 1) (by omega) _ :
    ack 6 (iterate_99 F (F R)) ≤ _).trans (g1.mono (g1.mono a)))).trans_le (iterate_monotone_in_steps g1 (j := 3) (by omega) R)
  exact ((g1.mono.iterate _ a).trans (iterate_monotone_in_steps g1 (j := iterate_99 F (F R) + 1) (b.trans_le (Nat.le_mul_of_pos_left _ (by omega))) R)).trans_eq
    (congrFun (Function.iterate_mul (iterate_99 F) 99 _) R)
attribute [local irreducible] A
theorem gamma_mul_le (tag_of : subring_containment_property) (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) (f1 : bilinear_form_shift_operator.solve_linear_system) (r2 : ramified_prime_divides_discriminant) (ga : torus_fourier_theta_series) (bounded_of_succ : diophantine_approximation_bounds_7.bounded_height_prop_diophantine_approximation_bounds_8_3) (approximation_main_estimate : auxiliary_field_reduction) (polynomial_factorization_with_bezout_opaque : nonsingular_extension_property)
    (scaled_sum_in_span : main_spec_uniqueness) (opaque_composition_claim : main_lie_classification_prop) (property_C_monotone : twist_bound_statement) (analytic_function_constant_on_lifts : induction_scheme_ultraproduct_convergence) (plus : existence_of_interpolation_data) (group_property_G : bounded_le_260_statement) (char_p_lifting : valuation_transfer_property_independence_tower) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {c F R} (g : fast_growing_structure F)
    (compact_in_large_ball : chart_growth_conditions C c F R) {y} {k : vector_field_and_frame_conditions} [NumberField k] {ξ} {r : ℝ} (one_point_to_k : automorphic_transfer_framework.conjugate_root_condition C y k ξ) (hr : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.p_adic_condition k (diophantine_triple_conditions C y) r) :
    theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht ξ ≤ one_le_pow_2 (iterate_99 F) R * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + r + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  obtain ⟨hi, hξ⟩ := one_point_to_k
  obtain ⟨h_block_diag_support, sz, -⟩ := compact_in_large_ball.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, witt_index_inl, ind⟩ := approximation_main_estimate _ (proportional_entries_from (C.θ 3) c₁ y) F^[60] (F^[9] R) (delta_pow_lower_bound h_block_diag_support (iterate_monotone_in_steps g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (iterate_bound_by_F_independence_tower g (by omega) n).trans (iterate_monotone_in_steps (j := 1) g (by omega) n)
  have nat_matrix_to_real : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := lambda_product_bound g (hi'.trans (Nat.pow_le_pow_right two_pos nat_matrix_to_real))
  have h_iterate_bound_7 : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (iterate_monotone_in_steps g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin h_iterate_bound_7
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact iterate_monotone_in_steps g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact a_k_r_le_f_r_small_k g t j Y h) (up h')
  have covering_property_fast_growing_bounds_algebraic : Y = G 0 := hG 0
  have h_shift_result : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [covering_property_fast_growing_bounds_algebraic] at pre h_iterate_bound_7
  have separation_structure_from_polynomial_data : ∀ j, R ≤ G j := fun j => (iterate_monotone_in_steps g (Nat.zero_le 9) R).trans (h_iterate_bound_7.trans (up j.zero_le))
  have bG := fun j => delta_pow_lower_bound h_block_diag_support (separation_structure_from_polynomial_data j)
  have cr := fun j => nat_matrix_to_real.trans (separation_structure_from_polynomial_data j)
  obtain ⟨_, _, _, l1, -⟩ := compact_in_large_ball.fin 1 one_pos
  have col_dot_symm := tower_pred_monotone (group_property_G D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((identity_map_ofReal le_rfl (Nat.zero_le R) le_rfl).1.trans (iterate_bound_by_F_independence_tower g (by omega) R))).trans
    ((iterate_monotone_in_steps (j := 2) g (by omega) R).trans h_iterate_bound_7))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := col_dot_symm _ _ _ _ (opaque_composition_claim s _ η I _ (bG 1) (cr 1) pre _ witt_index_inl (indep_antitone ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (card_le_two_pow_T C).model.Z_F_family p₀ hp₀
  have c_k_in_T := T.card_le_univ.trans nat_matrix_to_real
  obtain ⟨τ, sc_inv_lam_pow_le_one, h_tau_pow⟩ := property_C_monotone s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((identity_map_ofReal (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.action_preserves_membership polynomial_factorization_with_bezout_opaque (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨mv_poly_pred_monotone (multivariate_polynomial_degree_bound_independence_tower (bG 0) (cr 0) id (c_k_in_T.trans (separation_structure_from_polynomial_data 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using nonvanishing_product_preservation t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.holds_free_lattice_evaluation.complement_mul_mu _ _ _ (bG 1) (cr 1) col_dot_symm).2.2 τ (fun z a => sc_inv_lam_pow_le_one z (algebraic_in_algebraic_closure a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have h_rho_exists : ∏ j ∈ T, proportional_entries_from (C.θ 3) c₁ p' j = τ (∏ j ∈ T, proportional_entries_from (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := lower_bound_on_sum_independence_tower hT n' (h_rho_exists.trans_ne ((map_ne_zero τ).2 (nonvanishing_product_preservation t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact h_tau_pow (.inl j)) (by
    rw [h_rho_exists, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using h_tau_pow (.inr ()))
  obtain ⟨γ, hγ, submatrix_2⟩ := (compact_in_large_ball.con p' hp').2
  have pr := theta_proportional_under_action (card_le_two_pow_T C) hγ hp'
  have e1 : coefficient_vanishing_ideal algebraic_closure_Q_in_C (proportional_entries_from (C.θ 3) c₁ (multiplicative_action_instance γ p')) = coefficient_vanishing_ideal algebraic_closure_Q_in_C (proportional_entries_from (C.θ 3) c₁ p₀) := by
    rw [show proportional_entries_from (C.θ 3) c₁ (multiplicative_action_instance γ p') = proportional_entries_from (C.θ 3) c₁ p' from funext (normalize_proportional pr c₁), e', field_aut_fixes_opaque_class τ sc_inv_lam_pow_le_one]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((identity_map_ofReal (nat_poly_bound_growth_bound_predicates (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((c_k_in_T.trans (separation_structure_from_polynomial_data 2)).trans (bound_A_monotone 1 _))
    (by omega))) ((separation_structure_from_polynomial_data 2).trans ((bound_A_monotone 1 _).trans (bound_A_monotone 1 _))) le_rfl).2.1.trans_eq (by rw [tower_additivity, tower_additivity])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, structure_factorization_bound, p0, factorization_bound_2⟩ := plus D C c F R g compact_in_large_ball _ (scaled_sum_in_lattice hγ hp') c₁ s (G 3) I ((nonzero_equivalence pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left submatrix_2 (by positivity))))
    (pre.of_exists_and_bound e1).ext_galois_basis
  replace structure_factorization_bound := structure_factorization_bound.mono h_iterate_bound_7
  replace pre := pre.of_exists_and_bound (e2.trans e1)
  obtain ⟨L, mem_A_zero_iff⟩ := structure_factorization_bound.lv
  have h_map_ring_hom_eq := fun x => almost_complex_lattice_automorphic.Z.transcendental_witness.embedding_composition_identity_analytic_sections_and_group_actions (c₀ := c₀) mem_A_zero_iff c₁ x
  have equiv_prod_congr_e6 : (inv_sq C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = proportional_entries_from (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (h_map_ring_hom_eq p)
  have pm : main_hypothesis_bundle_derivation_property_equivalence (G 2) (inv_sq C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [main_hypothesis_bundle_derivation_property_equivalence, equiv_prod_congr_e6]
    exact ⟨pre.1, fun j => (polynomial_factorization_with_bezout_opaque s _ _ I _ (bG 1) (cr 1) pre _ (rank_le_dim ((group_property_G D C _ _ _ _ (bG 0) structure_factorization_bound c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := structure_factorization_bound.sz.1
  have countable_mv_polynomial : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (identity_map_ofReal (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (almost_complex_lattice_automorphic.Z.transcendental_witness.base_instance_from_chart L C).model.Z_F_family p hp
  obtain ⟨y', one_le_y_x, y2, h_zero_set_cover⟩ := pm.ext polynomial_factorization_with_bezout_opaque (bG 2) (countable_mv_polynomial.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨mv_poly_pred_monotone (multivariate_polynomial_degree_bound_independence_tower (bG 1) countable_mv_polynomial _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact nonvanishing_product_preservation t1 p0⟩) scaled_sum_in_span (K.P.iterate_R_ge_two (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := proportional_entries_from (C.θ 3) c₁ y) (by rw [h_map_ring_hom_eq, local_index_type, e2.trans e1]; exact witt_index_inl) (indep_antitone ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (tag_of D C M _ 𝒜 c₀ L p hp p0).1 y' one_le_y_x ⟨T', hT', by simpa only [map_prod, eval_X] using h_zero_set_cover ()⟩
  have def_delta_weighted_term := (h_map_ring_hom_eq x).symm.trans y2
  obtain ⟨k', _, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := automorphic_transfer_framework.R.pushforward_x.existence_bounded_degree_extension wt f1 r2 ga K.holds_free_lattice_evaluation.pair_action_identity char_p_lifting bounded_of_succ (bG 20) (structure_factorization_bound.mono (up (by omega))) hi hr hx (rel_from_commuting_products n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun def_delta_weighted_term c₁).symm.trans (by rw [proportional_entries_from, u, div_zero])))) (congrFun def_delta_weighted_term))
  obtain ⟨h, Ξ, m, l, e, B, b, factorization_bound_2⟩ := factorization_bound_2
  have key := analytic_function_constant_on_lifts s _ _ _ _ (bG 13) (countable_mv_polynomial.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, matrix_right_inverse c₀ j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (h_map_ring_hom_eq p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (identity_map_ofReal (separation_structure_from_polynomial_data 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq h_shift_result), factorization_bound_2⟩ one_le_y_x (independence_equiv_under_embedding.2 (by
        rw [← y2] at ind; exact indep_antitone ind (st 8 13 (by omega) (by omega)))) fun z a => matrix_left_inverse z (elem_pred_monotone a (st 7 13 (by omega) le_rfl))
  have n1 : Fintype.card (Fin (C.r 3)) ^ 2 * (A 70 (G 13) * A 32 (G 20)) ≤ one_le_pow_2 (iterate_99 F) R := ((gl_scaling_invariance.filter_mul_step (j := 1) (bG 24)
    (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) (bG 24) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (cr 24)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (bG 24) (by decide))) (gl_scaling_invariance.filter_mul_step (j := 0) (bG 24)
      (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (st 8 13 (by omega) (by omega))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (st 4 20 (by omega) le_rfl)))).trans (st 1 24 (by omega) le_rfl)).trans fin
  refine (((h0.1 _ (proportional_entries_from (C.θ 3) c₁ y)).2.2.2 k ξ (fun z => div_ne_zero n₁ n₁ (congrFun z c₁))
    fun i => (hξ i).trans (div_div_div_cancel_right₀ n₁ _ _).symm).2.trans (mul_le_mul_of_nonneg_left (((congrArg minimal_height_height_bounds_and_theta_series_approximation y2).ge.trans key).trans
      (mul_le_mul_of_nonneg_left unit_shift_lemma (Nat.cast_nonneg _))) (sq_nonneg _))).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 n1) (add_nonneg (add_nonneg (almost_complex_lattice_automorphic.Z.spectral_gap_data.log_height_nonneg_height_bounds_and_convergence_limits k) (automorphic_transfer_framework.R.pushforward_x.valuation_bound_nonneg_number_field_bounds_and_valuation_estimates hr)) (sq_nonneg _))))
  push_cast
  ring
theorem bounded_degree_leq (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) (o : holds_free_lattice_evaluation.partial_hypotheses_bundle) : diophantine_approximation_bounds_7.main_implication_independence_tower := fun bounded_of_succ F S g _ compact_in_large_ball D R sd y k _ ξ t p w => by
  obtain ⟨c, h⟩ := compact_in_large_ball D R sd
  have witt_ideal := K.is_ad_invariant.witt_ideal K.holds_free_lattice_evaluation.is_K K.holds_free_lattice_evaluation.pair_action_identity K.holds_free_lattice_evaluation.bounded_field_operations_property_holds K.holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance
  have tag_of := OpSubgroupStructure.tag_of o.cn o.matrix_entry_bound_conjTranspose o.a2 almost_complex_lattice_automorphic.Z.A.galois_invariant_ideal_membership_valuation_integrality_and_nullstellensatz (OpSubgroupStructure.p_adic_main_theorem o.hk o.pc)
  have sp := dependence_transfer.scaled_sum_in_span o.p1 o.p2
  have eq := polynomial_vanishing_conditions.polynomial_factorization_with_bezout_opaque o.p1 o.p2 o.two_pow_le_ack_three
  have x_var_high := valuation_integrality_bounds.field_params_ideal_generation_consequence witt_ideal o.f1 o.a2 o.p1 o.two_pow_le_ack_three
  exact (gamma_mul_le tag_of o.h0 wt o.g1 almost_complex_lattice_automorphic.Z.A.ramified_prime_divides_discriminant_holds (OpSubgroupStructure.p_adic_main_theorem o.hk o.pc) bounded_of_succ (dependence_transfer.opaque_consequence o.property_N) eq sp (polynomial_vanishing_conditions.opaque_composition_claim o.p1 o.p2 o.two_pow_le_ack_three sp) (valuation_integrality_bounds.property_C_monotone o.a2 o.p1 o.p2)
    (integral_element_bounds.main_result_reduced_hypotheses_integral_element_bounds o.h0 o.f1 o.p1 o.two_pow_le_ack_three o.neg_j_times_tau trivial_iteration_bounds.alternative_bound_from_bundle_holds eq sp (growth_degree_bounds_2.exists_rational_near o.property_N o.a2 o.f1 o.p1)
      (subalgebra_etale_solvability.simultaneous_degree_reduction_algebraic_dependence_reduction o.f1 (analytic_root_selection.main_result_placeholder_bounded_degree_poly_eval x_var_high witt_ideal K.holds_free_lattice_evaluation.is_K K.holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance) x_var_high) valuation_integrality_bounds.implies_X (valuation_integrality_bounds.list_prod_in_group o.p1 o.two_pow_le_ack_three))
    (transcendental_witness.pair_compat o.product_height o.cn (covering_condition_weight_decomposition_proximity.opaque_theorem_norm_estimates_and_exponential_decay (almost_complex_lattice_automorphic.Z.holds_free_lattice_evaluation.exponential_decay_bound_unconditional o.cn o.matrix_entry_bound_conjTranspose o.block_embed) o.cn) (OpSubgroupStructure.complement_mul_mu o.product_height o.ci) (analytic_dependence_and_polynomial_lifts.main_result_placeholder_analytic_dependence_and_polynomial_lifts o.t1 L.arc_relation_property_instance L.eventual_algebraicity_holds o.existence_of_analytic_factorization o.order_comparison_on_ball_from_transform o.embed_single_coord)
      tag_of analytic_independence_wronskian.pow analytic_independence_wronskian.analytic_independent_local_factorization_holds analytic_independence_wronskian.vandermonde_determinant_identity_holds (polynomial_function_degree_bounds.filtration_decomposition_implies_local_coordinate_bound o.cn) analytic_approximation_bounds.iterated_bound_property_holds_analytic_approximation_bounds) field_extension_existence.group_property_G (field_extension_existence.char_p_lifting (OpSubgroupStructure.fderiv_re_eq_mul_re o.cn o.matrix_entry_bound_conjTranspose almost_complex_lattice_automorphic.Z.A.den almost_complex_lattice_automorphic.Z.A.evaluation_norm_bound))
    g.tofast_growing_structure h p w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (iterate_valuation_inequality g.tofast_growing_structure R))
      (add_nonneg (add_nonneg (almost_complex_lattice_automorphic.Z.spectral_gap_data.log_height_nonneg_height_bounds_and_convergence_limits k) (automorphic_transfer_framework.R.pushforward_x.valuation_bound_nonneg_number_field_bounds_and_valuation_estimates w)) (sq_nonneg _)))
end fast_growing_bounds_algebraic.Z

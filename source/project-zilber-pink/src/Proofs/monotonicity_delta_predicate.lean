import Proofs.diophantine_height_bounds_4
import Proofs.power_chain_shimura
import Proofs.bounded_degree_approximation_2
import Proofs.lie_subalgebra_bottom
import Proofs.valuation_rank_monotone
import Proofs.flat_poly_structure
import Proofs.sc_iterate_growth
import Proofs.lie_ideal_dimension_bounds_2

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.approximation_and_span_properties
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework Set MvPolynomial
open automorphic_transfer_framework.augmented_filter_structure (good_sequence_properties compatible_tau_lie shifted_set is_toric_image_set slice_by_index bound_predicate)
open theta_series_lie_algebra.siegel_parabolic_covering (v_subset_x relation_at_zero separation_sufficient_condition separation_elimination)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix E E_geq_R_monotone_lower_bound)
open good_triples_height.A (from_degree_bound monotonicity_of_fiber_count_bounds ceil_t_pow)
open matrix_quadratic_form_bounds.F (theta_specialization)
open fast_growing_bounds_algebraic.K (sc_from_growth count_in_set sc_reaches_class)

theorem monotonicity_in_delta {n δ δ' : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ Γ V} (h : involutive_structure D μ₀ Γ δ V) (l : δ ≤ δ') : involutive_structure D μ₀ Γ δ' V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, a, s, f, b, c⟩ := u.1 v
    ⟨k, a.trans l, s, f, fun χ w => ⟨fun i => ⟨((b χ w).1 i).1.trans l, ((b χ w).1 i).2.trans l⟩, (b χ w).2⟩, c⟩, u.2⟩

theorem large_opaque_theorem_with_full_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (fx : approximation_growth_bounds.symplectic_structure) (matrix_map_subtype : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.covering_condition_graded_module_integrality) (l1 : dimension_and_lattice_properties) (h_dim_eval : weight_inclusion) (good_params_for_seven_instance : good_params_for_seven_diophantine_approximation_bounds_8) (auxiliary_result : period_map_analyticity)
    (fa : ∀ S, almost_complex_lattice_automorphic.bounded_N_property S → diophantine_height_bound.lie_ideal_chart_cover_axioms_bundle 9 S) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (li : fast_growing_bounds_algebraic.B.bounded_coefficient_growth) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2)
    (fst : direct_sum_decomposition.def_approximation_existence_bounded_height_polynomials_and_eigenform_existence) (sr : direct_sum_decomposition.def_growth_condition) (final_classification : direct_sum_decomposition.def_vanishing_condition) (inverse_shift_cancels : direct_sum_decomposition.m_def_13) (sep : direct_sum_decomposition.uniqueness_via_bilinear_form) : property_transfer_with_conjunction := by
  rintro F S one_point_to_k ⟨-, dg⟩ n D μ₀ p g r B 𝔲 e R M Γ property_embedding_monotone_in_R lv right_mul_end gp δ
  have G := one_point_to_k.to_onnf_abbrev.tofast_growing_structure
  have h_block_diag_support : 65536 ≤ R := property_embedding_monotone_in_R.2.2.1.1.1
  have ad_J_is_idempotent_cubed := diophantine_height_bound.scaled_cardinality lv
  have choice_b_le_T : good_triples_height.OpSubgroupStructure 7 g M := lv.mono (by norm_num) le_rfl
  have mul_e2_eq_self := ((S.C B.D).base M lv.1 ad_J_is_idempotent_cubed).1
  have lm := good_params_for_seven_instance g M choice_b_le_T r B _ _ _ mul_e2_eq_self
  obtain ⟨s0, mp, -⟩ := auxiliary_result n D μ₀ p g r B 𝔲 e M _ _ Γ lm gp
  obtain ⟨⟨-, -, ⟨c₁, h_main_conditions, go⟩, -⟩, ⟨𝒯, product_height⟩, par, -⟩ := lm
  obtain ⟨fiber_norm_scaling, ⟨k, kl, bs⟩, -⟩ := one_point_to_k.nm.nm B.D M R property_embedding_monotone_in_R.2.2.1.1 ⟨lv.1, ad_J_is_idempotent_cubed, right_mul_end⟩
  have r1 := (F_strictly_exceeds_identity G R).le
  have r2 := E_geq_R_monotone_lower_bound 1 (F R)
  have amf_construction : good_triples_height.size_bound_condition_good_triples_height g r M (F R) := ⟨(approximation_growth_bounds.E_monotone 95 right_mul_end).trans (iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) h_block_diag_support le_rfl), property_embedding_monotone_in_R.2.1.trans r1⟩
  obtain ⟨a₁, al, fs⟩ := fst g M r _ lv amf_construction
  have minimum_exponential_sum_implies_zero_derivative : E 3 R ≤ E 1 (F R) := (iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) h_block_diag_support le_rfl).trans r2
  have matrix_map_K_to_C : Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ E 1 (F R) := (good_triples_height.siegel_parabolic_covering.n_and_delta_power_bounded_by_E (δ := 0) (h_block_diag_support.trans r1) (Nat.le_of_add_right_le amf_construction.2)
    (Nat.le_of_add_left_le amf_construction.2) (right_mul_end.trans r1) (Nat.zero_le _) (good_triples_height.siegel_parabolic_covering.card_bound_finite_set g r M)).1
  have pair_set_bounded_dependence_structure : fast_growing_bounds_algebraic.growth_param_conditions (δ + R) := le_add_left h_block_diag_support
  have n1 : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) (F R) 1 := ⟨G.mono le_add_self⟩
  have shift_two : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) (E 1 (F R)) 2 := ⟨iterate_bound_step_diophantine_approximation_bounds_8 G (m := 1) (h_block_diag_support.trans r1) n1.le⟩
  generalize E 1 (F R) = b at r2 al fs minimum_exponential_sum_implies_zero_derivative matrix_map_K_to_C shift_two
  have sign_form : 65536 ≤ b := h_block_diag_support.trans (r1.trans r2)
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := sr n D μ₀ p g r B 𝔲 e R property_embedding_monotone_in_R
  have block_extract_lower_right : direct_sum_decomposition.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e b := ⟨t1.trans minimum_exponential_sum_implies_zero_derivative, t2.trans minimum_exponential_sum_implies_zero_derivative, fun i u v => fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds (sum_bounded_by_next_growth i u v) minimum_exponential_sum_implies_zero_derivative, fun t u A mem_A_zero_iff h i =>
    (opaque_implication_3 t u A mem_A_zero_iff h i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 minimum_exponential_sum_implies_zero_derivative) mem_A_zero_iff)⟩
  have sc := main_result (b := b) x matrix_map_subtype lv.1 ad_J_is_idempotent_cubed (by omega) bs
  have lw : direct_sum_decomposition.Lw e M (B.D.tag_of M) Γ := fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩
  replace final_classification := final_classification n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ sign_form al (by omega) (kl.trans r2) block_extract_lower_right fs sc lw δ
  replace inverse_shift_cancels := inverse_shift_cancels n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ sign_form al (by omega) (kl.trans r2) block_extract_lower_right fs sc lw
    (fun μ u μ' v => (mp.sep μ u μ' v).1) δ
  have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) δ 0 := ⟨le_self_add⟩
  have degree_triple : ∀ j ≤ 999, E j (δ + b) ≤ (sc_from_growth G pair_set_bounded_dependence_structure).tower_10_pow_100 4 := fun j l => iterate_bound_step_diophantine_approximation_bounds_8 G (m := 3) (le_add_left sign_form) (count_in_set (sc_from_growth G pair_set_bounded_dependence_structure) _ 3) l
  refine ⟨fun V v => ?_, ?_⟩
  swap
  · rintro _ ⟨𝒢, h, rfl⟩
    refine monotonicity_in_delta (δ := E 2 (δ + b)) (separation_sufficient_condition (X := automorphic_transfer_framework.affine_set D.bot_2 μ₀) (𝓕 := approximation_class_diophantine_approximation_bounds_8 D.bot_2 μ₀ Γ _) (fun _ u => u.1) fun μ u m => ?_)
      ((degree_triple 2 (by norm_num)).trans ((sc_from_growth G pair_set_bounded_dependence_structure).up (j := 99)))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => m ⟨u, mp.mem u, v⟩
    exact (separation_elimination (X := automorphic_transfer_framework.affine_set D.bot_2 μ₀) (𝓕 := approximation_class_diophantine_approximation_bounds_8 D.bot_2 μ₀ Γ _) (final_classification P (h P i)) u fun v => j v.2).imp fun f v =>
      ⟨v.1, fun q w => v.2.1 q ⟨w.1, w.2.2 P i⟩, v.2.2⟩
  obtain ⟨⟨h_homogeneous_6, hM⟩, -⟩ := a.b.exists_reduction_family_2 g r M _ _ go
  obtain ⟨𝒟, q, d1, d2⟩ := good_triples_height.siegel_parabolic_covering.diagonalization_with_degree_one a.l.orbit_stabilizer_axioms_2 (a.b.ps_val_galois g r M _ _ go) hM
  obtain ⟨f⟩ := fa S one_point_to_k.modular_form_norm_estimates g M lv ⟨r, ⊥, 𝒟, B⟩
  obtain ⟨g1, g2⟩ := dg g M choice_b_le_T _ f b ⟨⟨⟨amf_construction.1.trans r2, amf_construction.2.trans r2⟩, ((Fintype.card_fin _).symm.trans (Fintype.card_congr q)).trans_le matrix_map_K_to_C,
    fun i => (d1 i).trans_le (by omega), bot_le⟩, diophantine_approximation_bounds_7.integrality_monotone property_embedding_monotone_in_R.2.2.1 (r1.trans r2)⟩
  have hq : ∀ z i, f.closure_transfer_across_spans.θ z i = slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M) z (q.prodCongr (Equiv.refl _) i) := fun z i => congrArg (· * _) (d2 z.1 i.1)
  have deg : ∀ Z N, is_toric_image_set M ⊥ Z → bound_predicate M Z N → good_triples_height.parametric_algebraic_dependence (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M)) (matrix_quadratic_form_bounds.F.dim (B.X r)
      (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M))) Z) ((N + 2) ^ F b) Z := fun Z N u v => by
    have := theta_series_lie_algebra.lie_ideal_dimension_bounds.condition_transfer_under_equiv _ hq ((g2 N).2 Z u v)
    rwa [show f.closure_transfer_across_spans.good_dim Z = _ from congrArg (matrix_quadratic_form_bounds.F.dim (B.X r) · Z) (theta_series_lie_algebra.lie_ideal_dimension_bounds.invariant_under_reindexing_lie_ideal_dimension_bounds _ hq univ)] at this
  obtain ⟨ad, -, w⟩ := (h_dim_eval n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (ackermann_dominating_class.top_level_sigma_equals_base.ge (mem_connectedComponentIn p))
  rw [ackermann_dominating_class.top_level_sigma_equals_base] at w
  have no := (((l1 g r B).2 _ _).1 ad).1
  have norm_estimate_quadratic_remainder := property_embedding_monotone_in_R.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := submatrix_2 B.E R h_block_diag_support ⟨norm_estimate_quadratic_remainder.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (norm_estimate_quadratic_remainder.2.1.2 i j k))⟩
  obtain ⟨N, height_bound_implications, N2⟩ := (hc _ _ (top_component_in_algebra a bounded_complex_number_property_holds_root_norm_and_integrality li property_embedding_monotone_in_R)).1 _ no.2
  have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) R 0 := ⟨le_add_self⟩
  have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) (E 4 R) 1 := ⟨iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) h_block_diag_support le_add_self⟩
  have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) c 4 := ⟨cl.trans ((fast_growing_bounds_algebraic.K.infl_bound_via_A G (n := 4) (by norm_num) R).trans (G.mono.iterate 4 le_add_self))⟩
  have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) (F b) 3 := ⟨iterate_F_succ_bound G (m := 2) shift_two.le⟩
  have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) (Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M)) 2 := ⟨matrix_map_K_to_C.trans shift_two.le⟩
  have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) ((S.C B.D).r M) 1 := ⟨fiber_norm_scaling.trans n1.le⟩
  have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) (ceil_t_pow (Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M × Fin ((S.C B.D).r M)))) 8 := ⟨by rw [ceil_t_pow]; exact count_in_set _ _ _⟩
  have sigma_mem_W_iff : is_toric_image_set M ⊥ (augmented_filter_structure.jet_universe_contains_special_set M (shifted_set (e.lie_subalgebra_from_embedding ⊤) (e.σ μ₀))) := ⟨_, _, ad, ackermann_dominating_class.bot_le_lie_ideal _, rfl⟩
  have case_q_with_opaque_pair := s0.1 _ sigma_mem_W_iff
  have W_divisibility_four := monotonicity_of_fiber_count_bounds (from_degree_bound fx product_height case_q_with_opaque_pair (count_in_set (sc_from_growth G pair_set_bounded_dependence_structure) _ 9) (good_triples_height.A.parametric_algebraic_dependence.mono (deg _ ((sc_from_growth G pair_set_bounded_dependence_structure).tower_10_pow_100 6) sigma_mem_W_iff
    ⟨_, _, ad, ⟨has_poly_coeff_bound_one bounded_complex_number_property_holds_root_norm_and_integrality property_embedding_monotone_in_R (count_in_set _ _ _), N, height_bound_implications.trans (count_in_set _ _ _), N2⟩, rfl⟩) (count_in_set _ _ _))) (count_in_set (sc_from_growth G pair_set_bounded_dependence_structure) _ 11)
  have pr : ∀ Y ⊆ shifted_set (e.lie_subalgebra_from_embedding ⊤) (e.σ μ₀), ∀ z ∈ augmented_filter_structure.jet_universe_contains_special_set M Y, ∃ y ∈ Y, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M) y)
      (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M) z) ∧ z ∈ augmented_filter_structure.jet_universe_contains_special_set M {y} := fun Y s z u => by
    obtain ⟨y, i, -, j⟩ := automorphic_transfer_framework.hull_pairwise_connection a (fun _ m => v_subset_x case_q_with_opaque_pair.1 (automorphic_transfer_framework.element_in_closure (s m))) u
    exact ⟨y, i, (par _ (v_subset_x case_q_with_opaque_pair.1 (automorphic_transfer_framework.element_in_closure (s i))) _ (v_subset_x case_q_with_opaque_pair.1 (automorphic_transfer_framework.orbit_map_monotone s u))).2 j, j⟩
  have fb := box_sum_over_finite_set fx product_height (s0.1 _ f.spec.top) (count_in_set (sc_from_growth G pair_set_bounded_dependence_structure) _ 9) (good_triples_height.A.parametric_algebraic_dependence.mono (deg _ _ f.spec.top g1) (count_in_set _ _ _)) W_divisibility_four (count_in_set _ _ _) (count_in_set _ _ _)
    (fun _ => automorphic_transfer_framework.element_in_closure) fun z u => (pr _ subset_rfl z u).imp fun _ v => ⟨v.1, v.2.1⟩
  have prime_divisor_valuation_one : V ⊆ automorphic_transfer_framework.affine_set D μ₀ := v_subset_x (ackermann_dominating_class.from_lie_algebra_and_group_action (D := D.bot_2) v)
  have sV : e.σ '' V ⊆ shifted_set (e.lie_subalgebra_from_embedding ⊤) (e.σ μ₀) := (image_mono prime_divisor_valuation_one).trans w.ge
  refine separating_extension ((automorphic_transfer_framework.orbit_map_monotone sV).trans (v_subset_x case_q_with_opaque_pair.1)) fun z u m => ?_
  by_cases o : z ∈ augmented_filter_structure.jet_universe_contains_special_set M (shifted_set (e.lie_subalgebra_from_embedding ⊤) (e.σ μ₀))
  · obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := pr _ subset_rfl z o
    obtain ⟨μ, i, rfl⟩ := w.le one_le_y_x
    obtain ⟨φ, f1, f2, l_fixes_vector_c⟩ := separation_elimination (X := automorphic_transfer_framework.affine_set D.bot_2 μ₀) (𝓕 := approximation_class_diophantine_approximation_bounds_8 D.bot_2 μ₀ Γ δ) v i fun j =>
      m (automorphic_transfer_framework.orbit_map_monotone (singleton_subset_iff.2 (mem_image_of_mem _ j)) h_zero_set_cover)
    obtain ⟨j, t, ring_int_embedding, j_invariant_like, analytic, hb, t0, poly_size_bound⟩ := inverse_shift_cancels φ f1 μ i l_fixes_vector_c
    rw [← w] at analytic hb
    obtain ⟨P, ⟨⟨d, dl, hd⟩, p1⟩, p2, two_pow_le_ack_three⟩ := sep g r M B _ _ _ _ _ _ _ _ _ j t lv.1 ad_J_is_idempotent_cubed go mul_e2_eq_self product_height no case_q_with_opaque_pair fb ring_int_embedding analytic hb _ one_le_y_x t0
    have : sc_reaches_class (sc_from_growth G pair_set_bounded_dependence_structure) j 4 := ⟨j_invariant_like.trans (degree_triple 1 (by norm_num))⟩
    refine ⟨P, ⟨⟨d, dl.trans (count_in_set (sc_from_growth G pair_set_bounded_dependence_structure) _ 99), hd⟩, p1⟩, mt (relation_at_zero ⟨d, P, hd, p1, rfl⟩ y2).1 p2, fun z' u' => ?_⟩
    obtain ⟨_, ⟨μ', i', rfl⟩, def_delta_weighted_term, -⟩ := pr _ sV z' u'
    exact (relation_at_zero ⟨d, P, hd, p1, rfl⟩ def_delta_weighted_term).2 (two_pow_le_ack_three _ (sV (mem_image_of_mem _ i')) (poly_size_bound μ' (prime_divisor_valuation_one i') (f2 μ' i')))
  · obtain ⟨𝒢, h, h'⟩ := monotonicity_of_fiber_count_bounds W_divisibility_four ((sc_from_growth G pair_set_bounded_dependence_structure).up (j := 99))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => o (h'.ge ⟨u, v⟩)
    exact ⟨P, h P i, j, fun z' u' => (h'.le (automorphic_transfer_framework.orbit_map_monotone sV u')).2 P i⟩
end diophantine_approximation_bounds_7.approximation_and_span_properties

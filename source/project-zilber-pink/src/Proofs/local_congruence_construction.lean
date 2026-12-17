import Proofs.smooth_fiber_existence
import Proofs.analytic_covering_bound
import Proofs.ackermann_growth_bound_2
import Proofs.iterate_ackermann_bound
import Proofs.analytic_degeneracy_pigeonhole
import Proofs.pigeonhole_stabilized_subgroup

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.C
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial Filter Topology fast_growing_bounds_algebraic fast_growing_bounds_algebraic.analytic_diophantine_approximation
open matrix_quadratic_form_bounds (triplet_structure)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (sym restrict_upper finset_inr_univ sym_is_symm_inv sym_entry_analytic sym_injective_analytic_parametrization sym_matrix_is_symmetric)
open approximation_growth_bounds.analysis_matrix_tools (degree_monotonicity_analysis_matrix_tools lattice_extension product_of_bounded_functions_analysis_matrix_tools relation_decomposition_with_shift)
open good_triples_height.C.property_with_bound (floor_log_theta_inverse_over_f analytic_at_coe_map analytic_at_sym_composition_analytic_degeneracy_pigeonhole symm_membership_iff)
open almost_complex_lattice_automorphic.N.analytic_path_existence (bounded_power_scalar_mul jet_implies)
variable {g r M n Z b : ℕ} {B : augmented_filter_structure g} {κ : Type} {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝔉 : vec_2 B.D.n ℝ → Prop}

theorem main_construction_exists_instance : compatible_subring_structure fun 𝔉 c => parametrized_smooth_fiber_existence r M B θ 𝔉 n c where
  un ι _ 𝔉 c k h hk e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := by
    obtain ⟨i, T', u, w, x⟩ := theta_series_lie_algebra.N.adic_cover_finite_subcover (fun _ : ι => (c : ℝ)) (fun i p => 𝔉 i p.2) (fun p m => (hT p m).2.1)
      ((mul_le_mul_of_nonneg_right (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right c hk)
        (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)
    obtain ⟨p, m, p', m', k⟩ := h i e ι' L β Y T' v f Q e0 e1 c1 y hf hQ (fun p m => ⟨(hT p (u m)).1, w p m, (hT p (u m)).2.2⟩) x
    exact ⟨p, u m, p', u m', k⟩
  up _ _ _ _ h u l e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := h e ι' L β Y T v f Q e0 e1 c1 y hf hQ
    (fun p m => ⟨(hT p m).1, u _ (hT p m).2.1, (hT p m).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)

theorem bounded_construction_at_A22Z [Fintype κ] (matrix_to_complex : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2) (coe : good_triples_height.C.coefficient_integral_formula) (hahn_banach_instance : good_triples_height.C.affine_functional_hahn_banach) (h_main_implication : matrix_quadratic_form_bounds.good_uniformization_hypotheses.strip_domain_existence) (main_existence_statement_conclusion : main_existence_statement_analytic_covering) (h_mu_property : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds (g + 1) M b)
    (h1 : b ≤ Z) (h2 : g + r ≤ Z) (h3 : n ≤ Z) (compatible_homomorphism_data : growth_param_conditions Z) (ce : is_idempotent_adjoint_compatible B.D θ Z 𝔉) : parametrized_smooth_fiber_existence r M B θ 𝔉 n (A 22 Z) := by
  classical
  intro e ι equiv_data_structure_approximation_exponent_transfer β _ Y S v f Q he en h_cont_diff_2 hY hf hQ hS hc
  have h_degree_bound_3 := approximation_growth_bounds.smooth_fiber_analysis.degree_bound_closure_properties_holds
  obtain ⟨a, local_coefficient, w, u, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := ce
  obtain ⟨I, _, _, L₀, τ, z, s, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, main_result_final, main_classification_result, secondary_classification_result⟩ := main_existence_statement_conclusion g r a M b (A 1 Z) h_mu_property (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h1) (gl_scaling_invariance.ad (j := 0) compatible_homomorphism_data h2 local_coefficient)
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at c1 c2 abs_le_one_cases main_classification_result secondary_classification_result
  obtain ⟨L, l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound, le_H_plus_one_times_pi⟩ := W_cubed_zero I L₀ z _ _ (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) abs_le_one_cases c2
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound le_H_plus_one_times_pi
  have index_three : A (9 + 1) Z ≤ A 16 Z := gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)
  have bound_iterated : 16 ≤ A 16 Z := gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements compatible_homomorphism_data (by decide)
  have k_leq_R_bound : 2 * (n * (A 16 Z + A 16 Z)) ≤ A 19 Z := gl_scaling_invariance.filter_mul_step compatible_homomorphism_data (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements compatible_homomorphism_data (by decide)) (gl_scaling_invariance.filter_mul_step compatible_homomorphism_data (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h3) (gl_scaling_invariance.ad compatible_homomorphism_data le_rfl le_rfl))
  have card_le_two_pow_T : n + A 16 Z ≤ A 19 Z := gl_scaling_invariance.ad compatible_homomorphism_data (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h3) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))
  have block_matrix_assembly : zero_count_main.iterated_power_tower_bounded_height_finiteness (Fintype.card ι + (20 + 7) + 11) (A 19 Z) ≤ A 22 Z := by
    rw [← approximation_growth_bounds.unfolding_x, gl_scaling_invariance.tower_law_A (j := 21)]
    exact (diophantine_approximation_bounds_7.growth_bound_by_ackermann _ _).trans (ack_le_ack (by decide) (gl_scaling_invariance.ad compatible_homomorphism_data (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))
      (le_trans (by omega) (gl_scaling_invariance.ad compatible_homomorphism_data (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h3) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements compatible_homomorphism_data (show 38 ≤ _ by decide))))))
  obtain ⟨K, hK⟩ := approximation_growth_bounds.smooth_fiber_analysis.closure_membership_transfer_holds I L _ _ bound_iterated (by decide) choice_q_H_pi_bound m_divisible_by_three
  obtain ⟨F, f1, f2⟩ := approximation_growth_bounds.C.finite_subset_determines_variety_analytic_weierstrass (Set.range f)
  obtain ⟨F', q_bracket_bound, pm_identity⟩ := approximation_growth_bounds.C.finite_subset_determines_variety_analytic_weierstrass (Set.range Q)
  have witt_trunc_lift : ∀ t, sym (restrict_upper (τ t)) = τ t := fun t => sym_is_symm_inv (linear_bound_coefficient t).1.1
  choose k unit_shift_lemma pair_four_eq_neg_2 using fun n' : F => show ∃ k ≤ n, n'.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n'.2
    exact hj ▸ (hf j).1
  have spectral_sum_mul_e : ∀ x ∈ bounded_strip_region a, ∀ T (P : F), eval (slice_by_index (theta_series_lie_algebra.co M) θ ((T, w x) : B.P r)) P.1 = 0 ↔
      eval (fun i => theta_series_lie_algebra.co M T i.1 * u x i.2) P.1 = 0 := fun x m T P => by
    obtain ⟨c, c0, q⟩ := (w_of_WEx_identity x m).2.2.2.1
    rw [show slice_by_index (theta_series_lie_algebra.co M) θ ((T, w x) : B.P r) = fun i => c * (theta_series_lie_algebra.co M T i.1 * u x i.2) from funext fun i => by
      rw [slice_by_index, q]; exact mul_left_comm _ _ _, approximation_growth_bounds.C.hom_preserves_smul (pair_four_eq_neg_2 P), mul_eq_zero_iff_left (pow_ne_zero _ c0)]
  choose! tt ht using fun p hp => show ∃ t, ((τ t, w (z t)) : B.P r) = p from
    let ⟨x, m, q⟩ := w_of_EE_identity _ (hS p hp).2.1
    let ⟨t, t1, t2⟩ := main_result_final _ (hS p hp).1 x m
    ⟨t, Prod.ext t1 ((congrArg w t2).trans q)⟩
  have a1 : ∀ ξ, AnalyticAt ℂ (fun ξ : finset_inr_univ (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inl) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a2 : ∀ ξ, AnalyticAt ℂ (fun ξ : finset_inr_univ (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inr) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a3 : ∀ ξ : finset_inr_univ (g + r) ⊕ Fin a → ℂ, ξ ∘ Sum.inr ∈ bounded_strip_region a → AnalyticAt ℂ
      (fun ξ : finset_inr_univ (g + r) ⊕ Fin a → ℂ => to_lex_ordering ((sym (ξ ∘ .inl), w (ξ ∘ .inr)) : B.P r)) ξ := fun ξ m => analyticAt_pi_iff.2 (by
    rintro (i | i)
    exacts [sym_entry_analytic (a1 ξ) _ _, ((w_of_WEx_identity _ m).2.1 i).comp_of_eq (a2 ξ) rfl])
  obtain ⟨_, m1, _, double_poly_map, d, ζ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds⟩ := floor_log_theta_inverse_over_f (N := F ⊕ F') (B := finset_inr_univ (g + r) ⊕ Fin a)
    (ψ := Sum.elim (fun P p => eval (fun i => theta_series_lie_algebra.co M (sym (p.2 ∘ .inl)) i.1 * u (p.2 ∘ .inr) i.2) P.1)
      fun P p => eval (Sum.elim p.1 (to_lex_ordering ((sym (p.2 ∘ .inl), w (p.2 ∘ .inr)) : B.P r))) P.1)
    approximation_growth_bounds.C.analytic_weierstrass_division_claim zero_count_main.A.number_field_extension_bound_main h_degree_bound_3 matrix_to_complex K (L := L) (y := fun t => Sum.elim (restrict_upper (τ t)) (z t)) (continuous_pi (by
      rintro (i | i)
      exacts [((relation_decomposition_with_shift h_degree_bound_3 (main_classification_result _ _) abs_le_one_cases.partial_in_weierstrass).1 0).continuous, (continuous_apply i).comp abs_le_one_cases.analytic.continuous]))
    (fun t t' h => main_result_step_three (Prod.ext ((witt_trunc_lift t).symm.trans ((congrArg sym (funext fun i => congrFun h (.inl i))).trans (witt_trunc_lift t')))
      (funext fun i => congrFun h (.inr i)))) (by
      rintro (P | P) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          ((analytic_at_coe_map coe hahn_banach_instance M ((witt_trunc_lift t).symm ▸ (linear_bound_coefficient t).1) i.1).comp_of_eq ((a1 _).comp analyticAt_snd) rfl).mul
            (((w_of_WEx_identity _ (abs_le_one_cases.pair_set_bounded_dependence_structure t)).2.2.1 i.2).comp_of_eq ((a2 _).comp analyticAt_snd) rfl))
      · refine (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analyticAt_pi_iff.1
          ((a3 (Sum.elim (restrict_upper (τ t)) (z t)) (abs_le_one_cases.pair_set_bounded_dependence_structure t)).comp_of_eq analyticAt_snd rfl) i])
    (Sum.elim (fun i t => s t * theta_series_lie_algebra.co M (τ t) i.1 * u (z t) i.2) fun i t => to_lex_ordering ((τ t, w (z t)) : B.P r) i)
    (Sum.elim (fun P => rename (.inr ∘ .inl) P.1) fun P => rename (Sum.map id .inr) P.1) (D := A 16 Z + A 16 Z) (by
      rintro (i | i | i)
      exacts [product_of_bounded_functions_analysis_matrix_tools (degree_monotonicity_analysis_matrix_tools (lattice_extension l1 (secondary_classification_result i.1)) index_three) (choice_cp_log_q_bound i.2), degree_monotonicity_analysis_matrix_tools (lattice_extension l1 (main_classification_result i.1 i.2)) (by omega), degree_monotonicity_analysis_matrix_tools (le_H_plus_one_times_pi i) le_self_add]) (by
      rintro (P | P) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (pair_four_eq_neg_2 P).totalDegree_le.trans (unit_shift_lemma P)
      · obtain ⟨j, hj⟩ := q_bracket_bound P.2
        exact hj ▸ hQ j) (by
      rintro (P | P) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, witt_trunc_lift]
      · exact (congrArg (eval · P.1 = 0) (funext fun i => mul_assoc _ _ _)).to_iff.trans
          ((congrArg (· = 0) (approximation_growth_bounds.C.hom_preserves_smul (pair_four_eq_neg_2 P) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (linear_bound_coefficient t).2)))
      · exact (congrArg (eval · P.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (by omega) k_leq_R_bound (hK _ .inr _ (le_of_add_le_right card_le_two_pow_T) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t, w (z t))) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (P | P) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, witt_trunc_lift]
      · obtain ⟨j, hj⟩ := f1 P.2
        rw [← spectral_sum_mul_e _ (abs_le_one_cases.pair_set_bounded_dependence_structure _), ht p hp]
        exact hj ▸ (hS p hp).2.2.1 j
      · obtain ⟨j, hj⟩ := q_bracket_bound P.2
        rw [ht p hp]
        exact hj ▸ (hS p hp).2.2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans
        ((congrArg (fun t => ((τ t, w (z t)) : B.P r)) h).trans (ht q hq))]
      exact (mul_le_mul (Nat.cast_le.2 block_matrix_assembly) (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le (Nat.cast_pos.2 he)
        (Nat.cast_le.2 (by omega)))) (Real.rpow_nonneg (zero_le_one.trans hY) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 m1) (Finset.mem_image.1 double_poly_map)
  choose H H0 hH using main_hypotheses_implication_lie_lattice_entry_bounds
  have z0 : ζ 0 ∘ .inr ∈ bounded_strip_region a := eta2_over_eta3_cubed ▸ abs_le_one_cases.pair_set_bounded_dependence_structure _
  have s0 : sym (ζ 0 ∘ .inl) = τ (tt p) := eta2_over_eta3_cubed ▸ witt_trunc_lift _
  have op : IsOpen (bounded_strip_region a) := by
    rw [bounded_strip_region, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨ρ, r1, r2⟩ := bounded_power_scalar_mul ((((a3 _ z0).comp g2).eventually_analyticAt.and g1.eventually_analyticAt).and
    (((((a2 _).comp g2).continuousAt.eventually ((op.eventually_mem z0).and (eventually_nhdsWithin_iff.1 (w_of_WEx_identity _ z0).2.2.2.2))).and
      (((analytic_at_sym_composition_analytic_degeneracy_pigeonhole _).comp ((a1 _).comp g2)).continuousAt.eventually_mem ((h_main_implication g).1.mem_nhds ((symm_membership_iff (sym_matrix_is_symmetric _)).2
        (Set.mem_of_eq_of_mem s0 (linear_bound_coefficient _).1))))).and (existence_bound_lie_auxiliary.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))
  have o := jet_implies fun t ht => (r1 t ht).1.1
  rw [← eta2_over_eta3_cubed] at integer_null_vector_existence_result
  refine ⟨p, hp, p', hp', fun t => (sym (ζ (ρ * t) ∘ .inl), w (ζ (ρ * t) ∘ .inr)), fun t => d (ρ * t),
    ⟨⟨fun i => o (.inl i), fun t ht => (symm_membership_iff (sym_matrix_is_symmetric _)).1 (r1 t ht).2.1.2⟩, fun i => o (.inr i),
      fun t ht => (w_of_WEx_identity _ (r1 t ht).2.1.1.1).1, by_contra fun q => integer_null_vector_existence_result (r2 (fun s => ζ s = ζ 0) fun t ht => ?_)⟩,
    jet_implies (f := d) fun t ht => (r1 t ht).1.2, ?_, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht =>
      ⟨fun k => f2 _ (fun P => (spectral_sum_mul_e _ (r1 t ht).2.1.1.1 _ P).2 ((r1 t ht).2.2.1 (.inl P))) _ ⟨k, rfl⟩,
        fun l => pm_identity _ (fun P => (r1 t ht).2.2.1 (.inr P)) _ ⟨l, rfl⟩⟩⟩
  · have := of_not_not fun m => q ⟨t, ht, m⟩
    simp only [mul_zero, Prod.mk.injEq] at this
    exact funext (Sum.rec (congrFun (sym_injective_analytic_parametrization this.1)) (congrFun (of_not_not fun m => (r1 t ht).2.1.1.2 m this.2)))
  · show ((sym (ζ (ρ * 0) ∘ .inl), w (ζ (ρ * 0) ∘ .inr)) : B.P r) = p
    rw [mul_zero, s0, eta2_over_eta3_cubed]
    exact ht p hp
  · show d (ρ * 0) = _
    rw [mul_zero, analytic_zeta_polynomial_dependence_result, ht p' hp']
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem holds_analytic_covering (H : analytic_approximation_on_closed_ball.good_element_structure_graded_factorization_step) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (ce : uniform_iteration_covering) (eqv_scaling : step_two_norm_bound) (li : specific_iteration_function_exists) (property_C_monotone : twist_bound_statement) (p_lifts_to_ring : jet_patch_extension) (un : jet_uniqueness_up_to_twist) (no : main_approximation_bound_analytic_diophantine_approximation) (galois_span : analytic_diophantine_approximation.spectral_data_statement)
    (sg : congruence_entry_bound) (ac : approximation_data_main.main_approximation_implication_approximation_data_main) (matrix_to_complex : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2) (coe : good_triples_height.C.coefficient_integral_formula) (hahn_banach_instance : good_triples_height.C.affine_functional_hahn_banach) (h_main_implication : matrix_quadratic_form_bounds.good_uniformization_hypotheses.strip_domain_existence)
    (h_mu_property : ∀ g M, good_triples_height.OpSubgroupStructure 5 g M → approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M (approximation_growth_bounds.E 20 M)) (F S) : smooth_fiber_implication F S := fun main_existence_statement_conclusion G ge property_downward g M lv r B R amf_construction sd => by
  have l : OpSubgroupStructure M R := ⟨lv.1, lv.relation_energy_divides_M three_pos (le_trans (by omega) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 6 _)), (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1⟩
  obtain ⟨K, ζ, z, b₀, index_three, i⟩ := property_downward B.D M R sd l
  have u := J.infl_le_one_step G.tofast_growing_structure
  have germ_valuation_axioms : growth_param_conditions (F R) := sd.1.trans (u R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds h).trans (G.le x)
  have G_property_7 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (G.f_i_nonzero x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have bound_iterated : F R ≤ b := hb ▸ gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl
  have k_leq_R_bound : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have is_regular_zero : R ≤ F^[5] R := diophantine_approximation_bounds_7.iterate_F_monotone_diophantine_approximation_bounds_8 G.tofast_growing_structure (m := 0) (by decide) R
  have matrix_entrywise_bounded_bounded_integer_matrix : growth_param_conditions (F^[5] R) := sd.1.trans is_regular_zero
  have := diophantine_union H ho eqv_scaling p_lifts_to_ring un no galois_span property_C_monotone l.1 l.2.1 ((S.C B.D).base M l.1 l.2.1).1
    (li 1 ![ζ] _ germ_valuation_axioms (le_trans (by decide) germ_valuation_axioms) fun i => by rwa [Subsingleton.elim i 0]) (ge B.D R b sd bound_iterated).1 ce sg
    (ac B.D _ K M 1 _ _ b i (hb ▸ approximation_data_main.ackermann_monotone_in_level 3 index_three)) (main_construction_exists_instance (r := r) (M := M) (n := R)) (Z := F^[5] R)
    ((approximation_data_main.iterate_bound_ack7 (germ_valuation_axioms.trans bound_iterated) bound_iterated).trans ((G_property_7 _).trans (G.mono ((G_property_7 _).trans (G.mono ((fa _ (by decide)).trans (G.mono k_leq_R_bound)))))))
    fun _ => bounded_construction_at_A22Z matrix_to_complex coe hahn_banach_instance h_main_implication main_existence_statement_conclusion (h_mu_property _ M lv.bounded_succ_instance) (((approximation_growth_bounds.E_mono_left (by norm_num) M).trans amf_construction.1).trans is_regular_zero) (amf_construction.2.trans is_regular_zero) is_regular_zero matrix_entrywise_bounded_bounded_integer_matrix
  refine main_construction_exists_instance.up _ _ _ _ this (fun y ⟨P, p1, p2⟩ => ⟨P, approximation_data_main.compatibility_condition_le_mono p1 ((u R).trans bound_iterated), approximation_data_main.monotone_lower_bound_preservation_D p2 (one_div_le_one_div_of_le
    (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) sd.1)) (Nat.cast_le.2 ((u R).trans bound_iterated)))⟩) ?_
  exact (gl_scaling_invariance.filter_mul_step matrix_entrywise_bounded_bounded_integer_matrix (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.filter_mul_step matrix_entrywise_bounded_bounded_integer_matrix (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.filter_mul_step matrix_entrywise_bounded_bounded_integer_matrix (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) le_rfl))).trans ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (k := 9 * 3) (by decide)).trans
    ((diophantine_approximation_bounds_7.A_9i_le_iterated_F G.tofast_growing_structure 3 _).trans ((Function.iterate_add_apply F 3 5 R).ge.trans (diophantine_approximation_bounds_7.iterate_F_monotone_diophantine_approximation_bounds_8 G.tofast_growing_structure (by decide) R))))
end diophantine_approximation_bounds_7.C

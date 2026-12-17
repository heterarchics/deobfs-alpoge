import Proofs.diophantine_approximation_8
import Proofs.parameter_method_transcendence
import Proofs.inductive_fiber_predicates
import Proofs.approximation_data_algebra

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.J
open almost_complex_lattice_automorphic automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F
open theta_series_lie_algebra (pair_well_formed fixes_low_vectors)
open theta_series_lie_algebra.N (subset_X)
open fast_growing_bounds_algebraic (bounded_integral_element_bounded_integrality growth_param_conditions)
open fast_growing_bounds_algebraic.K (sc_from_growth count_in_set)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {R R' : ℕ}
theorem elem_pred_monotone {K : Type} [CommRing K] {z : K} (h : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R z) (l : R ≤ R') : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem contracted_sum_monotone_in_ring {D : data_bundle_almost_complex_lattice_automorphic} (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => elem_pred_monotone (h.2.2 j) l⟩
theorem integral_closure_implies_integral_element {D : data_bundle_almost_complex_lattice_automorphic} (h : bounded_integral_element_bounded_integrality D R) : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D R :=
  ⟨h.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i j k))⟩
theorem basis_integrality_monotone_in_ring {g : ℕ} {B : augmented_filter_structure g} (h : diophantine_approximation_bounds_7.basis_good_condition B R) (l : R ≤ R') : diophantine_approximation_bounds_7.basis_good_condition B R' :=
  ⟨contracted_sum_monotone_in_ring h.1 l, contracted_sum_monotone_in_ring h.2.1 l, contracted_sum_monotone_in_ring h.2.2.1 l, fun i j k => elem_pred_monotone (h.2.2.2 i j k) l⟩
theorem indexing_integrality_monotone_in_ring {g M : ℕ} {ι : separating_model_data g M} (h : diophantine_approximation_bounds_7.size_bound_condition_good_triples_height ι R) (l : R ≤ R') : diophantine_approximation_bounds_7.size_bound_condition_good_triples_height ι R' :=
  ⟨⟨⟨h.1.1.1.trans l, h.1.1.2.trans l⟩, h.1.2.1.trans l, fun i => (h.1.2.2.1 i).trans l, h.1.2.2.2.trans (Submodule.span_mono
    fun _ ⟨u, b, v, w⟩ => ⟨u, b, fun i j => (v i j).trans (Int.ofNat_le.2 l), w⟩)⟩, basis_integrality_monotone_in_ring h.2 l⟩
theorem relation_monotone_in_radius_integrality_and_diophantine_approximation {D : data_bundle_almost_complex_lattice_automorphic} {y} (h : fast_growing_bounds_algebraic.divisibility_structure D R y) (p : 0 < R) (l : R ≤ R') : fast_growing_bounds_algebraic.divisibility_structure D R' y := h.imp fun _ u =>
  ⟨fun i j => ⟨(u.1 i j).1.trans (Int.ofNat_le.2 l), (u.1 i j).2.trans (Int.ofNat_le.2 l)⟩,
    fast_growing_bounds_algebraic.approximation_data_main.monotone_lower_bound_preservation_D u.2 (one_div_le_one_div_of_le (Nat.cast_pos.2 p) (Nat.cast_le.2 l))⟩

theorem main_classification_theorem_integrality_and_diophantine_approximation (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (y₀ : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (two : polynomial_step_bound) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction)
    {infinite_place_coefficient_data : ℕ} (hκ : infinite_place_coefficient_data ≤ 7) (h_mu_property : theta_series_lie_algebra.existence_of_cover infinite_place_coefficient_data) (monomial_to_poly : diophantine_height_bound.property_existence_and_separation infinite_place_coefficient_data) (weighted_matrix_sum : diophantine_height_bound.rank_comparison_and_fiber_condition infinite_place_coefficient_data) (al : diophantine_height_bound.property_dimension_bound infinite_place_coefficient_data) (ju : diophantine_height_bound.analytic_extension_criterion infinite_place_coefficient_data) : diophantine_approximation_bounds_7.combined_hypothesis_prop := by
  rintro Φ 𝒮 one_point_to_k ⟨pd, iterated_power_tower_bounded_height_finiteness, cn, pigeonhole_congruence_pair⟩ g M lv ⟨r, 𝔲, D, B⟩ φ R amf_construction
  have span_of_algebra_map_image : good_triples_height.OpSubgroupStructure infinite_place_coefficient_data g M := lv.mono hκ le_rfl
  have choice_H_plus_one_le_2_b : good_triples_height.OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  have M0 := lv.1
  have h3 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 7 (g + 65536)))).trans lv.2
  obtain ⟨c₀, 𝒯, hg⟩ := h_mu_property g M span_of_algebra_map_image
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.compatible_structure_canonical_family.2.1
  have property_B_monotone_in_R : diophantine_approximation_bounds_7.basis_good_condition B R := amf_construction.2
  have transfer_relation_at_N : M ≤ R := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1.1.1
  have to_onnf_abbrev : g + r ≤ R := amf_construction.1.1.2
  obtain ⟨𝔰, s0, s1, s2, cancellation_mod_three⟩ : ∃ 𝔰 : fast_growing_bounds_algebraic.K.Sc, R = 𝔰.tower_10_pow_100 0 ∧ (∀ j, Φ (𝔰.tower_10_pow_100 j) = 𝔰.tower_10_pow_100 (j + 1)) ∧ (∀ j, fast_growing_bounds_algebraic.A 30 (𝔰.tower_10_pow_100 j) ≤ 𝔰.tower_10_pow_100 (4 + j)) ∧
      𝔰.tower_10_pow_100 99 = fast_growing_bounds_algebraic.iterate_99 Φ R := ⟨sc_from_growth one_point_to_k.to_onnf_abbrev.tofast_growing_structure property_B_monotone_in_R.1.1, rfl, fun j => ((sc_from_growth one_point_to_k.to_onnf_abbrev.tofast_growing_structure property_B_monotone_in_R.1.1).bounded_succ_instance j).symm, fun j =>
    (fast_growing_bounds_algebraic.K.infl_bound_via_A one_point_to_k.to_onnf_abbrev.tofast_growing_structure (n := 4) (by norm_num) _).trans_eq (Function.iterate_add_apply Φ 4 j R).symm, rfl⟩
  have i : ∀ {c}, c ≤ R → fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 c 0 := fun h => ⟨h.trans_eq s0⟩
  have up : ∀ j, R ≤ 𝔰.tower_10_pow_100 j := fun j => s0.trans_le (𝔰.up j.zero_le)
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound⟩ := And.intro (i le_rfl) (And.intro (i transfer_relation_at_N) (And.intro (i (le_self_add.trans to_onnf_abbrev))
    (And.intro (i (le_add_self.trans to_onnf_abbrev)) (i property_B_monotone_in_R.1.2.1.1))))
  obtain ⟨k₀, -, bs⟩ := (one_point_to_k.nm.nm B.D M R property_B_monotone_in_R.1 ⟨M0, h3, transfer_relation_at_N⟩).bs
  have hb := ((𝒮.C B.D).base M M0 h3).1
  obtain ⟨r1, -, r2⟩ := one_point_to_k.red B.D _ (contracted_sum_monotone_in_ring property_B_monotone_in_R.1 (up 0))
  replace r2 := (r2 M M0 (transfer_relation_at_N.trans (up 0))).2
  rw [s1] at r1 r2
  have red : ∀ z ∈ B.X r, ∃ γ, fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, bounded_matrix_approximation_condition (𝔰.tower_10_pow_100 20) (map_submodule_by_linear γ δ z) := fun z h =>
    let ⟨γ, u, v⟩ := theta_series_lie_algebra.pade_approximation_main.existence_delta_property a.G.f.gram_det_bounds a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.orbit_decomposition_axioms_2 fin_n_vector h.1
    let ⟨δ, d, w⟩ := r1 _ h.2
    ⟨γ, u, δ, d, v, relation_monotone_in_radius_integrality_and_diophantine_approximation w (M0.trans_le (transfer_relation_at_N.trans (up _))) 𝔰.up⟩
  obtain ⟨Γ, h_chi_ne_zero, hΓ⟩ := (theta_series_lie_algebra.lie_algebra_polynomial_separation.lie_representation_data a.G a.l a.b).finite_transversal_existence_galois_action_height_bounds (g := g) (r := r) M0 h2
  obtain ⟨T, c_k_in_T, hT⟩ := fast_growing_bounds_algebraic.approximation_data_main.exists_finite_set_bounded_card_compatibility B.D.n (𝔰.tower_10_pow_100 (0 + 1))
  obtain ⟨x₁, _, ex⟩ : ∃ x, fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 x 2 ∧ Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M) = x := ⟨M ^ (g + g), ⟨count_in_set 𝔰 _ _⟩, by simp⟩
  obtain ⟨x₂, _, eval_mv_poly_map⟩ : ∃ x, fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 x 2 ∧ Fintype.card (theta_series_lie_algebra.optional_ordered_pair r) = x := ⟨_, ⟨le_trans (by
    rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (count_in_set 𝔰 (r * r + 1) _)⟩, rfl⟩
  replace h_chi_ne_zero : Γ.card ≤ x₁.factorial * (4 * M) ^ (x₂ * x₁) := by rw [← ex, ← eval_mv_poly_map, ← Fintype.card_prod]; exact h_chi_ne_zero
  have iterate_six_unfold : fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 Γ.card 9 := ⟨h_chi_ne_zero.trans (count_in_set 𝔰 _ _)⟩
  have k_times_bounded_by_power_of_two : fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 T.card 9 := ⟨c_k_in_T.trans (count_in_set 𝔰 _ _)⟩
  have nu : Γ.card * T.card * Fintype.card (theta_series_lie_algebra.optional_ordered_pair r → matrix_quadratic_form_bounds.separating_model_data g M) * 𝔰.tower_10_pow_100 (20 + 1) * 3 ≤ fast_growing_bounds_algebraic.iterate_99 Φ R := by
    rw [Fintype.card_fun (α := theta_series_lie_algebra.optional_ordered_pair r), ex, eval_mv_poly_map]
    exact (count_in_set 𝔰 _ 99).trans_eq cancellation_mod_three
  have L := (l1 g r B).2
  have top_level_sigma_equals_base := fun V (cut : approximation_growth_bounds.definable_set_via_polynomials (B.X r) (slice_by_index D.θ ((𝒮.C B.D).θ M)) Set.univ R V) S Q => combined_existence_property (S := S) (Q := Q) (C := 𝔰.tower_10_pow_100 (20 + 1))
    a x₀ trace_nonneg_from_posdef l1 h3 hg D M0 (monomial_to_poly g M span_of_algebra_map_image r 𝔲 D h3 B _ _ _ hb).2 (fun p h =>
      (al g M span_of_algebra_map_image r 𝔲 D h3 B _ _ _ hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2) (weighted_matrix_sum g M span_of_algebra_map_image r 𝔲 D h3 B _ _ _ hb).2.2
    (ju g M span_of_algebra_map_image r 𝔲 D h3 B _ _ _ hb) red hΓ (T := T) (fun δ d => let ⟨t, u, _, w⟩ := r2 δ (set_antitone_in_M x₀.lv _ (one_dvd 3) d)
      ⟨t, (hT t).2 u, by simpa using mul_mem d (inv_mem (set_antitone_in_M x₀.lv _ h3 w)), w⟩) nu (cut.root_map_closed_map subset_rfl)
    (homogeneous_polynomial_separation a x₀ trace_nonneg_from_posdef l1 h_algebra_closure_prop M0 h2 (a.b.ps_val_galois g r M _ _ hg) D bs amf_construction.1.2.2.1 cut (count_in_set 𝔰 _ _) (count_in_set 𝔰 _ _))
  rw [← s1 20] at top_level_sigma_equals_base
  refine ⟨fun e V e0 modular_e6 cut k N F n1 hF => ?_, fun e V e0 modular_e6 cut s hs k N F n1 hF => ?_⟩
  · have hV : ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index D.θ ((𝒮.C B.D).θ M))) V := cut.root_map_closed_map subset_rfl
    have choice_triple_product_bound_choice_cardinality_bounds_3 := i modular_e6
    refine top_level_sigma_equals_base V cut _ _ (parameter_method_main_application a l1 cn choice_H_plus_one_le_2_b φ (indexing_integrality_monotone_in_ring amf_construction (up 20))) 0 e0 (count_in_set 𝔰 _ _) () k N N F (Nat.one_le_cast.2 n1) le_rfl
      fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, bound_g_by_beta_J⟩ := hF p m
    obtain ⟨integer_matrix_one, total_scale, -⟩ := transfer_property_under_alpha a l1 D.symm (subset_X hV v) u
    change closure_transfer_across_spans M 𝔲 p = jet_universe_contains_special_set M (shifted_set (B := B) (r := r) l x) at bound_g_by_beta_J
    rw [closure_transfer_across_spans, ← total_scale] at bound_g_by_beta_J
    obtain ⟨γ₀, g1, δ₀, g2, w, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := bound_g_by_beta_J.le (element_in_closure ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z integer_matrix_one).1).1).1)
    obtain ⟨w_of_EE_identity, w_of_WEx_identity, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w eta2_over_eta3_cubed
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((trace_nonneg_from_posdef g r B).1 γ₀ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l g1) δ₀ (set_antitone_in_M x₀.lv _ h3 g2)) ((trace_nonneg_from_posdef g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, sum_bounded_by_next_growth, opaque_implication_3⟩ := t' l'
    obtain ⟨implies_four_properties, implies_conjunction_of_properties, roundtrip, -⟩ := t2 w w_of_EE_identity
    rw [← show z = map_submodule_by_linear γ₀ δ₀ w from analytic_zeta_polynomial_dependence_result] at implies_four_properties implies_conjunction_of_properties roundtrip
    obtain ⟨-, t8, t9, -⟩ := opaque_implication_3 z implies_four_properties
    refine ⟨l'', t8 (implies_conjunction_of_properties ((((L _ _).1 v2).2 w).1 eta2_over_eta3_cubed)), and_le_E6 (sum_bounded_by_next_growth _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (box_sum_over_finite_set a x₀ trace_nonneg_from_posdef l1 h3 choice_q_H_pi_bound m_divisible_by_three D.symm implies_four_properties (roundtrip.ge.trans ?_))).trans (transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 D.symm i d integer_matrix_one).2.1.le)⟩
    rintro _ ⟨o, one_le_I_one, rfl⟩
    exact bound_g_by_beta_J.ge ⟨γ₀, g1, δ₀, g2, o, w_of_WEx_identity.le one_le_I_one, rfl⟩
  have hV : ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index D.θ ((𝒮.C B.D).θ M))) V := cut.root_map_closed_map subset_rfl
  have choice_triple_product_bound_choice_cardinality_bounds_3 := i modular_e6
  obtain ⟨D₂, e₁, q, d₂⟩ := pd B.D B.D _ (contracted_sum_monotone_in_ring property_B_monotone_in_R.1 (up 0)) (contracted_sum_monotone_in_ring property_B_monotone_in_R.1 (up 0))
  obtain ⟨E₂, e₂, q₂, d₃⟩ := pd B.E B.E _ (contracted_sum_monotone_in_ring property_B_monotone_in_R.2.2.1 (up 0)) (contracted_sum_monotone_in_ring property_B_monotone_in_R.2.2.1 (up 0))
  rw [s1] at d₂ d₃
  obtain ⟨B₂, rfl, h_dvd_trans⟩ := one_point_to_k.from_y (g + g) D₂ _ (count_in_set 𝔰 _ _) d₂
  have eta_l_sq_nonneg := bounded_approximation_from_condition (one_point_to_k.red B.E _ (contracted_sum_monotone_in_ring property_B_monotone_in_R.2.2.1 (up 0))).1 (one_point_to_k.red B.E _ (contracted_sum_monotone_in_ring property_B_monotone_in_R.2.2.1 ((up _).trans (s1 0).ge))).2.1
  rw [s1] at h_dvd_trans eta_l_sq_nonneg
  rw [s1] at eta_l_sq_nonneg
  obtain ⟨⟨a₁, delta_x_expansion_sum, matrix_right_inverse⟩, a₂, delta_eq_difference, matrix_left_inverse⟩ := And.intro (transfer_structure_congruence.integral_lift_result.main_result_instance_height_bounds_and_bounded_generators B.E _ (𝔰.f_preserves_bound 0) (integral_closure_implies_integral_element (contracted_sum_monotone_in_ring property_B_monotone_in_R.2.2.1 (up 0)))) (transfer_structure_congruence.integral_lift_result.main_result_instance_height_bounds_and_bounded_generators E₂ _ d₃.1 (integral_closure_implies_integral_element d₃))
  obtain ⟨c, h_main_implication, unit_shift_lemma⟩ := equivariant_approximation_existence 𝔰 q₂ x₀ eta_l_sq_nonneg matrix_right_inverse matrix_left_inverse ⟨𝔰.up⟩ ⟨(delta_x_expansion_sum.trans (s2 _)).trans 𝔰.up⟩ ⟨(delta_eq_difference.trans (s2 _)).trans 𝔰.up⟩
  obtain ⟨n, commutator_prop_imp, alg_indep_tactic⟩ := main_approximation_result_integrality_and_diophantine_approximation 𝔰 a l1 D.symm x₀ trace_nonneg_from_posdef q unit_shift_lemma (iterated_power_tower_bounded_height_finiteness g r B B B₂ e₁ E₂ e₂ _ q q₂ (count_in_set 𝔰 _ _) (basis_integrality_monotone_in_ring property_B_monotone_in_R (up _)) (basis_integrality_monotone_in_ring property_B_monotone_in_R (up _)) h_dvd_trans
    (contracted_sum_monotone_in_ring d₃ 𝔰.up)) amf_construction.1.2.2.2 h_main_implication ⟨(s1 _).le⟩ i_two_ge_one
  obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
  refine top_level_sigma_equals_base V cut _ _ (parameter_method_second_application a l1 y₀ two pigeonhole_congruence_pair choice_H_plus_one_le_2_b φ (indexing_integrality_monotone_in_ring amf_construction (up 20)) q (basis_integrality_monotone_in_ring h_dvd_trans 𝔰.up)) n e0 (count_in_set 𝔰 _ _) ⟨_, r₁⟩ k ⌊N⌋₊ N F n1
    (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
  obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6, colon_bound_2⟩ := hF p m
  exact (alg_indep_tactic _ s hs p (subset_X hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, bound_g_by_beta_J, height_one_spectrum_at_five, Nat.cast_le.2 (Nat.le_floor v6), colon_bound_2⟩
    z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, and_le_E6 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
end automorphic_transfer_framework.J

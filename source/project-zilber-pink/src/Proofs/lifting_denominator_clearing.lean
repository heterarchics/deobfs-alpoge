import Proofs.field_extension_witt

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.G
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure Matrix Set fast_growing_bounds_algebraic.U.minimal_idempotent_structure fast_growing_bounds_algebraic.K
open approximation_growth_bounds (definable_set_via_polynomials)
open matrix_quadratic_form_bounds.F (filtered_module_data)
variable {D E : data_bundle_almost_complex_lattice_automorphic} {M R R' d δ : ℕ} {K : IntermediateField ℚ ℂ}

theorem pt_continuous_at_cd (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (lv : F.theta_abelian_variety_heights) {S : zeta_measure_structure} (N : uniform_filtration_lift_structure ackermann_13 S) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : is_product_embedding e) (sd : bounded_integral_element_bounded_integrality D R)
    (property_embedding_monotone_in_R : bounded_integral_element_bounded_integrality E R) (l : OpSubgroupStructure M R) (c : Countable K.toSubfield) (k : ∀ z, vanishing_ideal_cone_geometry (ackermann_13 R) z → z ∈ K) {x y} (z : vec_concat e x y ∈ E.X)
    (u : definable_set_via_polynomials D.X ((S.C D).θ M) K δ (jet_universe_contains_special_set (D.tag_of M) {x})) (w : definable_set_via_polynomials D.X ((S.C D).θ M) K δ (jet_universe_contains_special_set (D.tag_of M) {y})) :
    definable_set_via_polynomials E.X ((S.C E).θ M) K 1 (jet_universe_contains_special_set (E.tag_of M) {vec_concat e x y}) := by
  have B := ((S.C E).base M l.1 l.2.1).1
  obtain ⟨α, a1, a2, a3⟩ := algebra_map_preserves_structure (D := D) (fun i => e (.inl i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e s
    obtain ⟨a', b', rfl⟩ := sumElimReindex_surjective e t
    rw [product_adjoint_mul_compat h, sumElimReindex_inl_recovers_x, sumElimReindex_inl_recovers_x, sumElimReindex_inl_recovers_x]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e s
    exact (sumElimReindex_inl_recovers_x a b).symm ▸ ((product_domain_iff h a b).1 m).1) sd.1
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := algebra_map_preserves_structure (D := D) (fun i => e (.inr i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e s
    obtain ⟨a', b', rfl⟩ := sumElimReindex_surjective e t
    rw [product_adjoint_mul_compat h, sumElimReindex_inr_recovers_xprime, sumElimReindex_inr_recovers_xprime, sumElimReindex_inr_recovers_xprime]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e s
    exact (sumElimReindex_inr_recovers_xprime a b).symm ▸ ((product_domain_iff h a b).1 m).2) sd.1
  refine field_reduction_countable_subfield dq c (base_implies_approximation_property lv B z) fun σ f p m => ?_
  obtain ⟨γ, g, _, rfl, rfl⟩ := id m
  obtain ⟨p, ⟨-, p1, p2⟩, -, -, two_pow_le_ack_three⟩ := equivariant_point_transfer (N.to_onnf_abbrev E D α 0 M M R property_embedding_monotone_in_R sd l l a1 (fun _ => idempotent_is_integral sd.1 (mul_zero (0 : ℝ))) a2)
    (fun t o => f t (k t o)) (group_action_preserves_subset lv g z)
  obtain ⟨q, ⟨-, q_bracket_bound, pm_identity⟩, -, -, ev_negation_identity⟩ := equivariant_point_transfer (N.to_onnf_abbrev E D β 0 M M R property_embedding_monotone_in_R sd l l bound_iterated (fun _ => idempotent_is_integral sd.1 (mul_zero (0 : ℝ))) k_leq_R_bound)
    (fun t o => f t (k t o)) (group_action_preserves_subset lv g z)
  obtain ⟨η, i, rfl⟩ := (B.sep q q_bracket_bound p p1).1 (relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric pm_identity) p2)
  obtain ⟨γ₁, g1, γ₂, g2, rfl⟩ := (mem_special_subset_iff_pair h lv l.2.1 γ).1 g
  obtain ⟨η₁, -, η₂, inv_gamma_mul_eq_one, rfl⟩ := (mem_special_subset_iff_pair h lv l.2.1 η).1 i
  obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e q
  simp only [a3, card_le_two_pow_T, action_pair_decompose, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime] at p1 two_pow_le_ack_three ev_negation_identity
  obtain ⟨s, s1, _, rfl, s2⟩ := field_automorphism_preserves_V u f ⟨_, g1, _, rfl, rfl⟩ ((product_domain_iff h _ _).1 p1).1 two_pow_le_ack_three
  obtain ⟨t, t1, _, rfl, t2⟩ := field_automorphism_preserves_V w f ⟨_, g2, _, rfl, rfl⟩ ((product_domain_iff h _ _).1 q_bracket_bound).2 ev_negation_identity
  exact ⟨_, m, ⟨_, (mem_special_subset_iff_pair h lv l.2.1 _).2 ⟨s, s1, η₂ * t, mul_mem inv_gamma_mul_eq_one t1, rfl⟩, _, rfl, by
    rw [action_pair_decompose, action_pair_decompose, s2, action_composition_group_action_height_bounds_2, t2]⟩, p2⟩
theorem monotone_in_bound_lifting_and_denominator_clearing {n r : ℕ} {L : structure_alt_jac n} {J} {θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ} {ζ} (h : presentation_data_descent_data_frobenius_lifting L J θ M R ζ) (l : R ≤ R') : presentation_data_descent_data_frobenius_lifting L J θ M R' ζ :=
  have k : ∀ {κ : Type} {P : MvPolynomial κ ℤ}, spectral_gap_data R P → spectral_gap_data R' P := fun p => ⟨p.1.trans l, fun m => (p.2 m).trans (Int.ofNat_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.ne, h.sep, h.alg.imp fun _ a => ⟨a.1, k a.2.1, a.2.2⟩,
    h.eqn.imp fun _ a => a.imp fun _ a => ⟨fun P p => k (a.1 P p), a.2⟩⟩
theorem ackermann_bounded_rank {F : ℕ → ℕ} (g : fast_growing_structure F) (h : ∀ R, growth_param_conditions R → F R ≤ ack 18 R) (s : ℕ) (b : growth_param_conditions (s + 65536)) : (sc_from_growth g b).tower_10_pow_100 99 ≤ entropy_bound_function s := by
  have k : ∀ j, (sc_from_growth g b).tower_10_pow_100 j ≤ ack 19 (s + 65536 + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((sc_from_growth g b).bounded_succ_instance j).trans_le ((h _ ((sc_from_growth g b).f_preserves_bound j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
  refine (k 99).trans ((ack_mono_right 19 ?_).trans_eq (ack_succ_succ 19 (s + 8)).symm)
  refine le_trans ?_ ((ack_le_ack (show 3 ≤ 19 by omega) (add_add_one_le_ack 20 (s + 7))).trans_eq (ack_succ_succ 19 (s + 7)).symm)
  have := Nat.lt_two_pow_self (n := s)
  rw [ack_three, show 20 + (s + 7) + 1 + 3 = s + 31 by omega, pow_add]
  omega

theorem main_result_lifting_and_denominator_clearing (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (main_bounded_result : approximate_eigenvector_condition) (embed_to_r_vector : automorphic_form_invariance_equiv) (fa : realization_and_frame_condition) (fr : analytic_torsor_property)
    (ho : automorphic_function_algebra) (al : master_axioms) (fl : bounded_set_finiteness) (ms : prop_diophantine_approximation_bound) (product_at_index_definition : evaluation_range_property) (mv : G.period_axiom) {F : ℕ → ℕ} (g1 : fast_growing_extends_ackermann F) (g2 : ∀ R, growth_param_conditions R → F R ≤ ack 18 R)
    (product_height : exists_auxiliary_structure ackermann_13) (y0_in_domain_X : covering_property_fast_growing_bounds_algebraic F) (pair_set_bounded_dependence_structure : fast_growth_property F) (weight_div_mul_left : auxiliary_field_reduction F) : galois_automorphisms_alg_closure := fun n L J M s m submatrix_2 M0 block_matrix_type bounded_integral_matrix => by
  have g := g1.tofast_growing_structure
  have b : growth_param_conditions (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (sc_from_growth g b).tower_10_pow_100 i := fun i => le_self_add.trans ((sc_from_growth g b).up (Nat.zero_le i))
  have subspace_rank_closure : ∀ i, choice_admissibility L ((sc_from_growth g b).tower_10_pow_100 i) := fun i => ⟨submatrix_2.1.trans (o i), fun a j k => (submatrix_2.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', delta_x_expansion_sum, delta_eq_difference⟩ := y0_in_domain_X n L _ b (subspace_rank_closure 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ delta_x_expansion_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : bounded_integral_element_bounded_integrality D ((sc_from_growth g b).tower_10_pow_100 1) := ⟨(sc_from_growth g b).f_preserves_bound 1, subspace_rank_closure 1, delta_eq_difference⟩
  obtain ⟨E, e, h, property_embedding_monotone_in_R⟩ := exists_doubling_with_embedding sd
  replace sd := monotone_in_rank_bound sd ((sc_from_growth g b).up (j := 2))
  replace property_embedding_monotone_in_R := monotone_in_rank_bound property_embedding_monotone_in_R (count_in_set (sc_from_growth g b) _ 2)
  have l : OpSubgroupStructure M ((sc_from_growth g b).tower_10_pow_100 2) := ⟨M0, block_matrix_type, bounded_integral_matrix.trans (o 2)⟩
  obtain ⟨S, N, implies_E⟩ := universal_constructible_structure_exists product_height
  obtain ⟨a, a1, r, θ, ζ, z, monomial_to_poly, iterated_power_tower_bounded_height_finiteness⟩ := weight_div_mul_left D _ M _ sd (implies_E D) l
  obtain ⟨c, k, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := pair_set_bounded_dependence_structure D _ M _ sd (implies_E D) l
  obtain ⟨c', k', one_le_y_x, y2, h_zero_set_cover⟩ := pair_set_bounded_dependence_structure E _ M _ property_embedding_monotone_in_R (implies_E E) l
  have iterate_f_bound := ackermann_bounded_rank g g2 s b
  have up : ackermann_13 ((sc_from_growth g b).tower_10_pow_100 2) ≤ (sc_from_growth g b).tower_10_pow_100 3 := (g1.f_i_nonzero _).trans ((sc_from_growth g b).bounded_succ_instance 2).ge
  refine ⟨r, (mv _ _ J m _ delta_x_expansion_sum M _ r θ ζ _ (monotone_in_bound_lifting_and_denominator_clearing monomial_to_poly (((sc_from_growth g b).bounded_succ_instance 2).ge.trans ((sc_from_growth g b).up.trans iterate_f_bound)))
    fun d K f t p v => ?_).imp fun _ w => ⟨ζ, w⟩⟩
  have := iterate_reachability g b
  have : sc_reaches_class (sc_from_growth g b) a 3 := ⟨a1.trans ((sc_from_growth g b).bounded_succ_instance 2).ge⟩
  have : sc_reaches_class (sc_from_growth g b) (A 1 ((sc_from_growth g b).tower_10_pow_100 3)) 4 := ⟨construct_submodule_family g b 3 1 le_rfl⟩
  have a_9_le_g_r : A 9 ((sc_from_growth g b).tower_10_pow_100 2) ≤ (sc_from_growth g b).tower_10_pow_100 30 := construct_submodule_family g b 2 28 le_rfl
  have d0 := (intermediate_field_countable f).2
  have y : 3 ≤ entropy_bound_function s * d := le_trans (by decide) ((((sc_from_growth g b).f_preserves_bound 99).trans iterate_f_bound).trans (Nat.le_mul_of_pos_right _ d0))
  have matrix_entry_bound_conjTranspose := fun p (v : Over D.L D.y₀ θ K p) => (iterated_power_tower_bounded_height_finiteness K t 1 _).1 (over_implies_approximation_property lv fa ho monomial_to_poly v)
  have mt : ∀ p ∈ D.X, rational_cast_linear_maps D.L D.y₀ (D.minimal_sub_object p) p := fun p u => ⟨⟨(L.projection_satisfies_relation u).2.1, u, (L.projection_satisfies_relation u).2.2⟩, fun _ w => sInf_le ⟨w.1, w.2.2⟩⟩
  refine ⟨?_, fun U φ i j w => ?_⟩
  · obtain ⟨γ, i, j⟩ := exists_galois_intermediate_field n1 proj_second_component lv main_bounded_result embed_to_r_vector fr al ms l sd ((S.C D).base M M0 block_matrix_type).1 x1 f
      (IntermediateField.adjoin_simple_le_iff.2 t z) (matrix_entry_bound_conjTranspose p v)
    replace j := integral_lift_result.mono j ((pow_le_pow_bound y ((Nat.pow_le_pow_left (Nat.mul_le_mul_right d ((n0_times_c0_cubed_bound _).trans ((count_in_set (sc_from_growth g b) _ 99).trans iterate_f_bound))) k).trans
      (Nat.pow_le_pow_right (by omega) (c0_prime_bound.trans (count_in_set (sc_from_growth g b) _ 30)))) a_9_le_g_r).trans
        (Nat.pow_le_pow_right (by omega) ((count_in_set (sc_from_growth g b) _ 99).trans iterate_f_bound)))
    refine ⟨γ, i, {t | cast_vec_int_to_rat t ∈ D.minimal_sub_object (multiplicative_action_instance γ p) ∧ ∀ i, |t i| ≤ ((entropy_bound_function s * d) ^ entropy_bound_function s : ℕ)}, fun t u i => by exact_mod_cast u.2 i,
      (congrArg (rational_cast_linear_maps D.L D.y₀ · _) (le_antisymm (Submodule.span_le.2 (forall_mem_image.2 fun _ => And.left))
        (integral_lift_result.lift_equiv j fun t u w => Submodule.subset_span ⟨t, ⟨u, w⟩, rfl⟩))).mpr (mt _ (group_action_preserves_subset lv i v.1))⟩
  · obtain rfl := i.unique (mt p v.1)
    obtain ⟨K', f1, f2, l_fixes_vector_c⟩ := extend_field_containing_R fl ((sc_from_growth g b).f_preserves_bound 3) f
    have monomial_to_poly : ∀ {V}, definable_set_via_polynomials D.X ((S.C D).θ M) K (a * 1) V → definable_set_via_polynomials D.X ((S.C D).θ M) K' (a * 1) V := fun u =>
      u.imp fun _ u => ⟨fun P q => ⟨(u.1 P q).1, fun m => f2 ((u.1 P q).2 m)⟩, u.2⟩
    have q := (product_domain_iff h _ _).2 ⟨v.1, w.1⟩
    obtain ⟨γ, i, u⟩ := exists_galois_intermediate_field n1 proj_second_component lv main_bounded_result embed_to_r_vector fr al ms l property_embedding_monotone_in_R ((S.C E).base M M0 block_matrix_type).1 one_le_y_x f1 (l_fixes_vector_c _ (integral_element_ring_monotone (N.nm E M _ property_embedding_monotone_in_R l).ζ up))
      (pt_continuous_at_cd dq lv N h sd property_embedding_monotone_in_R l (intermediate_field_countable f1).1 (fun t o => l_fixes_vector_c t (integral_element_ring_monotone o up)) q (monomial_to_poly (matrix_entry_bound_conjTranspose p v)) (monomial_to_poly (matrix_entry_bound_conjTranspose _ w)))
    obtain ⟨α, -, β, -, rfl⟩ := (mem_special_subset_iff_pair h lv block_matrix_type γ).1 i
    refine (den lv action_preserves_subspace_and_rank product_at_index_definition h property_embedding_monotone_in_R j q i u).imp fun T t => ⟨t.1, t.2.1.trans ((pow_le_pow_bound y (pow_le_pow_bound y ((Nat.pow_le_pow_left ?_ k').trans
      (Nat.pow_le_pow_right (by omega) (y2.trans (count_in_set (sc_from_growth g b) _ 30)))) a_9_le_g_r) a_9_le_g_r).trans
        (Nat.pow_le_pow_right (by omega) ((count_in_set (sc_from_growth g b) _ 99).trans iterate_f_bound))), t.2.2⟩
    rw [mul_comm d, ← mul_assoc]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul_right _ (h_zero_set_cover 1)).trans ((count_in_set (sc_from_growth g b) _ 99).trans iterate_f_bound))
theorem top (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (main_bounded_result : approximate_eigenvector_condition) (embed_to_r_vector : automorphic_form_invariance_equiv) (fa : realization_and_frame_condition) (fr : analytic_torsor_property)
    (ho : automorphic_function_algebra) (al : master_axioms) (fl : bounded_set_finiteness) : goal_g := fun symplectic_adjoint_linear_map lifted_char_poly_eval ms product_at_index_definition mv _ ok =>
  main_result_lifting_and_denominator_clearing n1 proj_second_component dq lv action_preserves_subspace_and_rank main_bounded_result embed_to_r_vector fa fr ho al fl ms product_at_index_definition mv ok.to_onnf_abbrev.1 ok.to_onnf_abbrev.2 ok.product_height ok.y0_in_domain_X (pair_set_bounded_dependence_structure symplectic_adjoint_linear_map lifted_char_poly_eval ok)

end fast_growing_bounds_algebraic.G

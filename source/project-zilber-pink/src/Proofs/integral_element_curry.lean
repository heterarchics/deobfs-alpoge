import Proofs.polynomial_vanishing_valuation
import Proofs.iterated_approximation_bounds
import Proofs.diophantine_transfer_bounds_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.U.minimal_idempotent_structure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Matrix MvPolynomial fast_growing_bounds_algebraic.K Set
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization filtered_module_data)
variable {D E : data_bundle_almost_complex_lattice_automorphic} {j R R' : ℕ} {e : Fin j × Fin D.n ≃ Fin E.n}

theorem integral_element_ring_monotone {K : Type} [CommRing K] {z : K} (h : vanishing_ideal_cone_geometry R z) (l : R ≤ R') : vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem monotone_in_rank_bound (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => integral_element_ring_monotone (h.2.2 i) l⟩
theorem idempotent_is_integral {K : Type} [CommRing K] (b : growth_param_conditions R) {z : K} (h : z * z = z) : vanishing_ideal_cone_geometry R z := by
  have : (2 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) b
  refine ⟨.X ^ 2 - .X, fun e => by simpa [Polynomial.coeff_X] using congrArg (·.coeff 2) e,
    le_trans (by compute_degree) (Int.ofNat_le.1 this), fun i => ?_, by simp [sq, h]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, abs_le]
  split_ifs <;> omega
theorem iterated_function_upper_bound_field_reduction_and_iterate_bounds (R : ℕ) : R ≤ ackermann_13 R := (lt_ack_right _ R).le
theorem curry_uncurry_identity {α : Type} (z : vec_2 E.n α) : (reindex_family_via_equiv_structure_transfer_via_reindexing e fun i a => z (e (i, a))) = z := funext fun k => congrArg z (e.apply_symm_apply k)
theorem uncurry_curry_projection {α : Type} (p : Fin j → vec_2 D.n α) (i) : (fun a => reindex_family_via_equiv_structure_transfer_via_reindexing e p (e (i, a))) = p i := funext fun a => by
  simp only [reindex_family_via_equiv_structure_transfer_via_reindexing, Equiv.symm_apply_apply]
variable (e) in
def linear_map_lift (i : Fin j) : Matrix (Fin D.n) (Fin E.n) ℚ := of fun a k => if e (i, a) = k then 1 else 0
theorem indicator_matrix_vector_property (h : product_dimension_structure e) (i) : compatible_embedding_structure E D (linear_map_lift e i) 0 ∧ ∀ z, map_to_real_x (linear_map_lift e i) *ᵥ z + 0 = fun a => z (e (i, a)) := by
  have k : ∀ z, linear_map_lift e i *ᵥ z = fun a => z (e (i, a)) := fun z => funext fun a => by simp [linear_map_lift, mulVec, dotProduct]
  have k' : ∀ z, map_to_real_x (linear_map_lift e i) *ᵥ z + 0 = fun a => z (e (i, a)) := fun z => funext fun a => by
    simp [linear_map_lift, map_to_real_x, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun z u => k' z ▸ (h.2.1 _).1 ((curry_uncurry_identity z).symm ▸ u) i⟩, k'⟩
  · have := h.1 ℚ (fun i a => x (e (i, a))) fun i a => y (e (i, a))
    rw [curry_uncurry_identity, curry_uncurry_identity] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, this, k, k, k, uncurry_curry_projection]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(bounded_lattice_approximation.trivial_submodule_point_properties (lift_to_extended_index D)).2.1, zero_mem _⟩ : D.minimal_sub_object 0 ≤ ⊥) u), mulVec_zero]
theorem theta_pair_proportional_vectors (alternating_form : bounded_equivalence_instance_one) (h_witness_44 : transfer_structural_properties) {S : zeta_measure_structure} (N : uniform_filtration_lift_structure ackermann_13 S) (h : product_dimension_structure e) (d : bounded_integral_element_bounded_integrality D R) (d' : bounded_integral_element_bounded_integrality E R) (ring_int_embedding : 0 < j) (l : j ≤ ackermann_13 R) :
    complex_invariance (A 27 (ackermann_13 R)) (pair_in_scaled_fiber_product E.X ((S.C E).θ 3) (reindexed_product_function e ((S.C D).θ 3))) := by
  have lv : OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have B' := ((S.C E).base 3 three_pos dvd_rfl).1
  have := product_factorization_from_chart_relation (d.1.trans (iterated_function_upper_bound_field_reduction_and_iterate_bounds R)) ((Fintype.card_fin _).trans_le (N.nm E 3 R d' lv).r)
    ((Fintype.card_fin _).trans_le (N.nm D 3 R d lv).r) alternating_form l fun i => N.to_onnf_abbrev E D (linear_map_lift e i) 0 3 3 R d' d lv lv
      (fun a k => idempotent_is_integral d.1 (by simp only [linear_map_lift, of_apply]; split_ifs <;> simp)) (fun _ => idempotent_is_integral d.1 (mul_zero (0 : ℝ))) (indicator_matrix_vector_property h i).1
  simp only [(indicator_matrix_vector_property h _).2] at this
  refine (congrArg (complex_invariance _) (funext fun p => propext ?_)).mpr this
  refine ⟨fun ⟨y, u, s, t, s0, t0, o⟩ => ⟨t, t0, _, fun i => ⟨y, u, s, 1, s0, one_ne_zero, Prod.ext (congrArg Prod.fst o :)
    (one_smul _ _).symm⟩, congrFun (congrArg Prod.snd o :)⟩, fun ⟨t, t0, u, g, o⟩ => ?_⟩
  choose y m s s' s0 t' q using g
  have x := fun i => (h.2.1 _).1 ((curry_uncurry_identity (y i)).symm ▸ m i)
  choose a a0 r using fun i => show valid_params_probabilistic_independence_bounds ((S.C D).θ 3 fun a => y ⟨0, ring_int_embedding⟩ (e (i, a))) ((S.C D).θ 3 fun a => y i (e (i, a))) from
    let ⟨γ, g, k⟩ := (B'.sep _ (m ⟨0, ring_int_embedding⟩) _ (m i)).1 ⟨(s i)⁻¹ * s ⟨0, ring_int_embedding⟩, mul_ne_zero (inv_ne_zero (s0 i)) (s0 _), by
      rw [mul_smul, eq_inv_smul_iff₀ (s0 i)]
      exact (congrArg Prod.fst (q i) :).symm.trans (congrArg Prod.fst (q ⟨0, ring_int_embedding⟩) :)⟩
    let ⟨β, c, _, w, z⟩ := ((h_witness_44 D E j e (S.C D) h).2.2.2 _ _).1 ⟨γ, g, _, (curry_uncurry_identity _).symm, (curry_uncurry_identity _).trans k⟩ i
    (B.sep _ (x _ i) _ (x i i)).2 ⟨β, c, w ▸ z⟩
  refine ⟨_, m ⟨0, ring_int_embedding⟩, _, t * ∏ i, s' i * a i, s0 ⟨0, ring_int_embedding⟩, mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (t' i) (a0 i)), Prod.ext (congrArg Prod.fst (q ⟨0, ring_int_embedding⟩) :) (funext fun c => (o c).trans ?_)⟩
  simp only [show ∀ i, u i = _ from fun i => (congrArg Prod.snd (q i) :), r, reindexed_product_function, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_assoc]
theorem construct_submodule_family {F : ℕ → ℕ} (g : fast_growing_structure F) (b : growth_param_conditions R) (i n : ℕ) {k x : ℕ} (h : x ≤ (sc_from_growth g b).tower_10_pow_100 i) (l : k ≤ 9 * n := by omega) :
    A k x ≤ (sc_from_growth g b).tower_10_pow_100 (n + i) :=
  (infl_bound_via_A g l x).trans ((g.mono.iterate n h).trans_eq (Function.iterate_add_apply F n i R).symm)

theorem iterate_combination_bound {F : ℕ → ℕ} (g : fast_growing_structure F) (b : growth_param_conditions R) (k x i j : ℕ) [sc_reaches_class (sc_from_growth g b) k i] [sc_reaches_class (sc_from_growth g b) x j] :
    sc_reaches_class (sc_from_growth g b) (iterated_power_tower_bounded_height_finiteness k x) (1 + (max j i + 1)) :=
  ⟨(iterated_bound_succ k x).trans ((ack_le_ack (by omega) le_rfl).trans (construct_submodule_family g b _ 1 (k := 1) (count_in_set _ _ _ le_rfl)))⟩
theorem iterate_reachability {F : ℕ → ℕ} (g : fast_growing_structure F) (b : growth_param_conditions R) (n x i : ℕ) [sc_reaches_class (sc_from_growth g b) x i] : sc_reaches_class (sc_from_growth g b) (F^[n] x) (n + i) :=
  ⟨(g.mono.iterate n (count_in_set (sc_from_growth g b) x i le_rfl)).trans_eq (Function.iterate_add_apply F n i R).symm⟩
def fast_growth_property (F : ℕ → ℕ) : Prop := simplified_uniform_bound fun D C M R => ∃ c k, fast_growing_bounds_algebraic.F.field_covering_bound D M (C.θ M) (C.ζ M) c k ∧ k ≤ F^[9] R ∧
  ∀ δ, c δ 1 ≤ F^[19] (δ + R)
theorem pair_set_bounded_dependence_structure (symplectic_adjoint_linear_map : fast_growing_bounds_algebraic.F.spec_condition_for_adjoined) (lifted_char_poly_eval : fast_growing_bounds_algebraic.F.reduction_exists) {F : ℕ → ℕ} (ok : sufficient_hypotheses_structure F) : fast_growth_property F := fun D C M R sd implies_E l => by
  obtain ⟨S, N, rfl, -⟩ := implies_E.filtration_matroid implies_E
  obtain ⟨B, al⟩ := (S.C D).base M l.1 l.2.1
  have g := ok.to_onnf_abbrev.1.tofast_growing_structure
  refine ⟨_, _, lifted_char_poly_eval D M _ _ _ l.1 l.2.1 B _ _ _ al (symplectic_adjoint_linear_map S D M l.1 l.2.1 _ (IntermediateField.mem_adjoin_simple_self ℚ _))
    (ok.exists_decomposition D _ M R sd implies_E l) (ok.cast_to_complex D _ M R sd implies_E l) (le_trans (by decide) ((sc_from_growth g sd.1).f_preserves_bound 1))
    ((Fintype.card_fin _).trans_le ((N.nm D M R sd l).r.trans (ok.to_onnf_abbrev.1.f_i_nonzero R))), ?_, fun δ => ?_⟩
  · have : sc_reaches_class (sc_from_growth g sd.1) (F R) 1 := ⟨le_rfl⟩
    exact count_in_set (sc_from_growth g sd.1) _ 9
  · have b : growth_param_conditions (δ + R) := sd.1.trans le_add_self
    have : sc_reaches_class (sc_from_growth g b) (F R) 1 := ⟨g.mono le_add_self⟩
    have : sc_reaches_class (sc_from_growth g b) δ 0 := ⟨le_self_add⟩
    have : sc_reaches_class (sc_from_growth g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
    have := iterate_combination_bound g b
    simp only [taylor_determinant]
    exact count_in_set (sc_from_growth g b) _ 19

theorem main_result_bound (fx : approximation_growth_bounds.symplectic_structure) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (lv : F.theta_abelian_variety_heights) (main_bounded_result : approximate_eigenvector_condition) (embed_to_r_vector : automorphic_form_invariance_equiv) (fr : analytic_torsor_property) (witt_ideal : lie_ideal_nerette_bound) (alternating_form : bounded_equivalence_instance_one) (fl : bounded_set_finiteness)
    (nat_poly_bound_growth_bound_predicates : matrix_transform_vanishing) (h_witness_44 : transfer_structural_properties) (par : multivariate_polynomial_vanishing_property) (key : degree_growth_transfer) {F : ℕ → ℕ} (g1 : fast_growing_extends_ackermann F) (pair_set_bounded_dependence_structure : fast_growth_property F) (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (R : ℕ) (sd : bounded_integral_element_bounded_integrality D R)
    (implies_E : is_constructible_curve C) : degree_bound_function_property D (C.θ 3) fun d => iterate_99 F (d + R) := fun d V v dg => by
  classical
  obtain ⟨product_height, rfl⟩ := implies_E
  have N := product_height.choose_spec
  have implies_E : ∀ E, is_constructible_curve (product_height.choose.C E) := fun E => ⟨product_height, rfl⟩
  generalize product_height.choose = S at *
  have g := g1.tofast_growing_structure
  have b : growth_param_conditions (d + R) := sd.1.trans le_add_self
  have up : ∀ i {x}, x ≤ (sc_from_growth g b).tower_10_pow_100 i → ackermann_13 x ≤ (sc_from_growth g b).tower_10_pow_100 (i + 1) := fun i x l =>
    (g1.f_i_nonzero x).trans ((g.mono l).trans ((sc_from_growth g b).bounded_succ_instance i).ge)
  have m_divisible_by_three : ∀ i, OpSubgroupStructure 3 ((sc_from_growth g b).tower_10_pow_100 i) := fun i => ⟨three_pos, dvd_rfl, le_trans (by decide) ((sc_from_growth g b).f_preserves_bound i)⟩
  have : sc_reaches_class (sc_from_growth g b) d 0 := ⟨le_self_add⟩
  have : sc_reaches_class (sc_from_growth g b) R 0 := ⟨le_add_self⟩
  have : sc_reaches_class (sc_from_growth g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
  have : sc_reaches_class (sc_from_growth g b) ((S.C D).r 3) 1 := ⟨(N.nm D 3 _ (monotone_in_rank_bound sd le_add_self) (m_divisible_by_three 0)).r.trans (up 0 le_rfl)⟩
  have := iterate_reachability g b
  obtain ⟨j, hj⟩ : ∃ j, j = filter_mul_step (Fintype.card (Fin ((S.C D).r 3))) d + D.n + 1 := ⟨_, rfl⟩
  have : sc_reaches_class (sc_from_growth g b) j 8 := ⟨by rw [hj, filter_mul_step]; exact count_in_set _ _ _⟩
  obtain ⟨E, e, h, property_embedding_monotone_in_R⟩ := nat_poly_bound_growth_bound_predicates D j
  replace property_embedding_monotone_in_R := monotone_in_rank_bound (property_embedding_monotone_in_R _ (monotone_in_rank_bound sd (count_in_set (sc_from_growth g b) R 8)) (count_in_set _ _ _)) (count_in_set (sc_from_growth g b) _ 9)
  have ne := N.nm E 3 _ property_embedding_monotone_in_R (m_divisible_by_three 9)
  have : sc_reaches_class (sc_from_growth g b) ((S.C E).r 3) 10 := ⟨ne.r.trans (up 9 le_rfl)⟩
  have G : ∀ i, 14 ≤ i → complex_invariance ((sc_from_growth g b).tower_10_pow_100 i) (pair_in_scaled_fiber_product E.X ((S.C E).θ 3) (reindexed_product_function e ((S.C D).θ 3))) := fun i l => P.approx_relation_monotone_approximation_and_algebraic_transfer
    (theta_pair_proportional_vectors alternating_form h_witness_44 N h (monotone_in_rank_bound sd (count_in_set _ _ _)) property_embedding_monotone_in_R (by omega) ((count_in_set (sc_from_growth g b) j 9).trans (iterated_function_upper_bound_field_reduction_and_iterate_bounds _)))
      ((construct_submodule_family g b 10 3 (up 9 le_rfl)).trans ((sc_from_growth g b).up (by omega)))
  obtain ⟨⟨𝒯, m⟩, -, cl, -⟩ := h_witness_44 D E j e (S.C D) h
  have B := ((S.C E).base 3 three_pos dvd_rfl).1
  have c1 := fun W => (main_bounded_result E 3 _ _ _ three_pos dvd_rfl B W).trans (cl W)
  have g_inverse_lipschitz : E.tag_of 3 ≤ E.tag_of 1 := fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  have c2 : ring_like_structure_on_relation E.L E.y₀ (E.tag_of 3) = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X (theta_specialization (reindexed_product_function e ((S.C D).θ 3))) := funext fun W => propext
    ((fr E _ g_inverse_lipschitz W).trans (((embed_to_r_vector E _ g_inverse_lipschitz).2.1 W).trans (cl W)))
  choose P k p0 matrix_right_inverse matrix_left_inverse p1 p2 using par (Fin ((S.C D).r 3)) (good_dim D ((S.C D).θ 3) V) d j _ ((sc_from_growth g b).f_preserves_bound 8) (count_in_set _ _ _) (count_in_set _ _ _) (count_in_set _ _ _)
  have integer_matrix_one : definable_set_via_polynomials E.X (reindexed_product_function e ((S.C D).θ 3)) univ ((sc_from_growth g b).tower_10_pow_100 15) {z ∈ E.X | ∀ c, eval (reindexed_product_function e ((S.C D).θ 3) z ∘ c) (P c) = 0} :=
    ⟨range fun c => rename c (P c), forall_mem_range.2 fun c => ⟨⟨k c, (matrix_right_inverse c).trans (construct_submodule_family g b 10 5 (count_in_set _ _ _)),
      (matrix_left_inverse c).rename_isHomogeneous⟩, fun _ => trivial⟩, by simp only [forall_mem_range, eval_rename]⟩
  obtain ⟨K, f1, f2, l_fixes_vector_c⟩ := exists_countable_field_containing_elements fl ((sc_from_growth g b).f_preserves_bound 14)
  have total_scale := field_reduction_countable_subfield dq f2 (main_result_step_one ((sc_from_growth g b).f_preserves_bound 15) (count_in_set _ _ _) (count_in_set _ _ _) witt_ideal alternating_form (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer (chart_symmetry ((sc_from_growth g b).f_preserves_bound 14) (count_in_set _ _ _)
    (count_in_set _ _ _) (G 14 le_rfl)) (construct_submodule_family g b 14 1 le_rfl)) integer_matrix_one ((c1 _).2 (restrict_field_and_universe integer_matrix_one).1)) fun σ f y u => by
    obtain ⟨y', a, -, -, t, -, o⟩ := equivariant_point_transfer (G 14 le_rfl) (fun z w => f z (l_fixes_vector_c z w)) u.1
    refine ⟨y', u, ⟨a.2.1, fun c => ?_⟩, a.2.2⟩
    have := (map_eval σ.toRingHom _ (P c)).symm.trans ((congrArg _ (u.2 c)).trans (map_zero _))
    rw [show map σ.toRingHom (P c) = P c from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans
      (p1 c σ (fun z w => f z (l_fixes_vector_c z (integral_element_ring_monotone w (construct_submodule_family g b 9 5 (count_in_set _ _ _))))) n)] at this
    rw [o]
    exact (homogeneous_eval_scalar_mul (matrix_left_inverse c) t _).trans (mul_eq_zero_of_right _ this)
  obtain ⟨c, _, pair_set_bounded_dependence_structure, -, c0_prime_bound⟩ := pair_set_bounded_dependence_structure E _ 3 _ property_embedding_monotone_in_R (implies_E E) (m_divisible_by_three 9)
  obtain ⟨w_of_EE_identity, ω, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := (pair_set_bounded_dependence_structure _ le_rfl g_inverse_lipschitz _ (c2 ▸ (restrict_field_and_universe integer_matrix_one).1)).2 _ _ 1 K one_pos f1
    (l_fixes_vector_c _ (integral_element_ring_monotone ne.ζ ((up 9 le_rfl).trans (sc_from_growth g b).up))) total_scale
  have : sc_reaches_class (sc_from_growth g b) (A 27 ((sc_from_growth g b).tower_10_pow_100 15)) 18 := ⟨construct_submodule_family g b 15 3 le_rfl⟩
  have : sc_reaches_class (sc_from_growth g b) (A 1 ((sc_from_growth g b).tower_10_pow_100 14)) 15 := ⟨construct_submodule_family g b 14 1 le_rfl⟩
  have : sc_reaches_class (sc_from_growth g b) (A 27 ((sc_from_growth g b).tower_10_pow_100 40)) 43 := ⟨construct_submodule_family g b 40 3 le_rfl⟩
  simp only [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul, Nat.cast_le] at w_of_WEx_identity
  replace w_of_WEx_identity := w_of_WEx_identity.trans ((Nat.mul_le_mul_right _ (c0_prime_bound _)).trans (count_in_set (sc_from_growth g b) _ 40))
  unfold supported_on_finset is_maximal_irreducible_in codimension_irreducible_component_dimension_3 dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3 at W_Ex_zero_if_EE_eigen
  unfold is_maximal_irreducible_in codimension_irreducible_component_dimension_3 dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3 at w_of_EE_identity W_cubed_zero
  rw [c2] at w_of_EE_identity W_cubed_zero W_Ex_zero_if_EE_eigen
  obtain ⟨Θ, t1, t2⟩ := key D E j e (S.C D) h _ ((sc_from_growth g b).tower_10_pow_100 55) V _ ((sc_from_growth g b).f_preserves_bound 55) (count_in_set _ _ _) (hj ▸ Nat.lt_succ_self _) v (restrict_field_and_universe integer_matrix_one).1
    (fun q u => ⟨(h.2.1 q).2 fun i => automorphic_forms.complex_factorization.filter_set_subset_of_base v.1 (u i), fun c => by
      simpa only [reindexed_product_function, uncurry_curry_projection, Function.comp_def] using
        p2 c _ _ _ _ V ((S.C D).base 3 three_pos dvd_rfl).1.model v rfl dg q u⟩)
    (fun W l w => fast_growing_bounds_algebraic.F.dimension_bound_via_homogeneous_polynomials ⟨fx.subfield_automorphism_ext, fx.galois_irred_dim, fx.smoothness_lifted_2, fx.clifford_identities, fx.valuation_bounds_3, fx.dimension_equals_height, fx.height_bound_implies_2, fx.lie_adjoint_bilinear_forms, fx.gaussian_sum_period_domain_2, fx.discriminant_bounds, fx.nonzero_divisor_lifting⟩ m w
      fun c => ⟨P c, k c, p0 c, matrix_left_inverse c, fun y u => (l u).2 c⟩)
    ⟨w_of_EE_identity, Nat.cast_le.2 (W_cubed_zero.trans (w_of_WEx_identity.trans (sc_from_growth g b).up)), fun W w c => by
      obtain ⟨⟨Z, one_le_y_x, y2⟩, -⟩ := W_Ex_zero_if_EE_eigen W w
      obtain ⟨Q, q⟩ := (good_triples_height.A.fiber_card_bound_and_dim_bound fx m (δ := (sc_from_growth g b).tower_10_pow_100 45) (lt_def_2 ((sc_from_growth g b).f_preserves_bound 15) (count_in_set _ _ _) (count_in_set _ _ _) witt_ideal alternating_form (G 15 (by omega)) m)
        (count_in_set _ _ _) (count_in_set _ _ _) (good_triples_height.A.monotonicity_of_fiber_count_bounds (main_result_step_one ((sc_from_growth g b).f_preserves_bound 40) (count_in_set _ _ _) (count_in_set _ _ _) witt_ideal alternating_form (G 40 (by omega))
          (good_triples_height.A.monotonicity_of_fiber_count_bounds (restrict_field_and_universe one_le_y_x).2 w_of_WEx_identity) ((c1 Z).1 (restrict_field_and_universe one_le_y_x).1)) (count_in_set _ _ _))).2 W y2 c
      exact ⟨_, Q, Nat.cast_le.2 (by rw [good_triples_height.A.ceil_t_pow]; exact count_in_set _ _ _), q⟩⟩
  exact ⟨Θ, degree_bound_monotone_field_reduction_and_iterate_bounds t1 (construct_submodule_family g b 55 44 le_rfl), t2⟩
theorem symplectic_subring_embedding (fx : approximation_growth_bounds.symplectic_structure) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (lv : F.theta_abelian_variety_heights) (main_bounded_result : approximate_eigenvector_condition) (embed_to_r_vector : automorphic_form_invariance_equiv) (fr : analytic_torsor_property) (witt_ideal : lie_ideal_nerette_bound) (alternating_form : bounded_equivalence_instance_one) (fl : bounded_set_finiteness) :
    hypotheses_chain := fun nat_poly_bound_growth_bound_predicates h_witness_44 par key symplectic_adjoint_linear_map lifted_char_poly_eval _ ok => main_result_bound fx dq lv main_bounded_result embed_to_r_vector fr witt_ideal alternating_form fl nat_poly_bound_growth_bound_predicates h_witness_44 (implies_polynomial_property par) key ok.to_onnf_abbrev.1 (pair_set_bounded_dependence_structure symplectic_adjoint_linear_map lifted_char_poly_eval ok)

end fast_growing_bounds_algebraic.U.minimal_idempotent_structure

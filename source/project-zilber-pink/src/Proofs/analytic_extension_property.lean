import Proofs.covering_density_bounds
import Proofs.analytic_zero_locus
import Proofs.algebraic_power_trace

set_option autoImplicit false
noncomputable section
open fast_growing_bounds_algebraic.F
namespace almost_complex_lattice_automorphic.bounded_lattice_approximation.M
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
open almost_complex_lattice_automorphic.L
theorem center_minimality_under_group_action (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : almost_complex_lattice_automorphic.F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (alg : master_axioms) : minimal_set_structure := by
  rintro D M κ _ θ 𝒯 m0 ad_J_is_idempotent_cubed b
  have downward_map : ∀ U y, D.good_sequence_properties U y → h_omega_set D.L D.y₀ U = D.shifted_set U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, specific_abbreviation D M S ↔ ∃ U y, D.good_sequence_properties U y ∧ S = jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← downward_map U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [downward_map U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (le_H_plus_one_times_pi D ⊥ p (trivial_submodule_point_properties hp)).2.2.2.2.1
  have le : ∀ U, D.good_sequence_properties U p → D.shifted_set (D.minimal_sub_object p) p ⊆ D.shifted_set U p := fun U a v h => ⟨h.1, integral_form_monotone (V := D.minimal_sub_object p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.good_sequence_properties U y → p ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) → ∃ γ ∈ D.tag_of M, D.good_sequence_properties (U.map (int_vec_to_rat γ).mulVecLin) p ∧
      multiplicative_action_instance γ '' D.shifted_set U y = D.shifted_set (U.map (int_vec_to_rat γ).mulVecLin) p ∧ D.product_height (U.map (int_vec_to_rat γ).mulVecLin) p = D.product_height U y := by
    rintro U y a ⟨γ, hγ, v, boolean_component_weight, rfl⟩
    obtain ⟨o, e⟩ := (galois_gl_finite_fiber_3 D U y (strong_implies_weak_condition a)).1 v boolean_component_weight
    obtain ⟨c, d, f⟩ := transpose_2 lv action_preserves_subspace_and_rank (((lv D M).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, span_membership_under_map (by simpa using add_mem boolean_component_weight.2 a.2.2)⟩, by rw [← d, equivalence_of_members boolean_component_weight.2], f.trans e⟩
  have good_dim := fun U y (a : D.good_sequence_properties U y) => (alg D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed b U y (strong_implies_weak_condition a)).2
  have spectral_sum_mul_e : p ∈ neighborhood_set_def D M p := subset_of_saturation _ _ (y_in hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, spectral_sum_mul_e⟩, fun S h => ?_⟩, good_dim _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, boolean_component_weight, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c boolean_component_weight)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (action_composition_group_action_height_bounds_2 _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ spectral_sum_mul_e)
    exact ⟨_, c, f.trans ((good_dim U y a).symm.trans ((congrArg _ e.symm).trans (good_dim _ _ am))),
      map_preserves_dependence (((lv D M).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (jet_universe_contains_special_set (D.tag_of M)) (((galois_gl_finite_fiber_3 D _ p (strong_implies_weak_condition am)).2.1 U (strong_implies_weak_condition a) (le U a)).2 e.le)⟩
end almost_complex_lattice_automorphic.bounded_lattice_approximation.M
namespace almost_complex_lattice_automorphic.transcendence_degree.M
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Metric Filter
open MvPolynomial (eval)
open matrix_quadratic_form_bounds (is_algebraically_dependent matrix_eq_entrywise valid_params_probabilistic_independence_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} {y : ℂ → vec_2 D.n ℝ} [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (vec_2 D.n ℝ)}
theorem relation_monotone_zero_level (B : D.Base M θ 𝒯) (hy : D.is_good_embedding_p_adic_galois_framework y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.jet_implies i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem special_vector_sum_or_zero (ch : N.arc_relation_property) (property_N : N.structural_axioms) (B : D.Base M θ 𝒯) (hy : D.is_good_embedding_p_adic_galois_framework y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.is_good_embedding_p_adic_galois_framework fun t => y (r * t) := by
  have index_three : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 index_three))
  obtain ⟨r, height_zero_real, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := relation_monotone_zero_level B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds index_three)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 height_zero_real.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg height_zero_real.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have implies_E := implies_E ch property_N hy height_zero_real r1
  rw [← im, Set.image_image] at implies_E
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      implies_E ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem relation_image_theta_series_lie_algebra (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (B : D.Base M θ 𝒯) (hy : D.is_good_embedding_p_adic_galois_framework y) : ∃ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := relation_monotone_zero_level B hy
  have Y_main : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have ax_schining_main := (matrix_left_inverse _ _ _ _ _ B.model).1 _ Y_main ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, ax_schining_main, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem coordinate_function_property (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (B : D.Base M θ 𝒯) (ax_schining_main : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    is_algebraically_dependent (matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W) fun t => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have good_dim := (proj_second_component _ _ _ _ _ B.model).2 W c₀ ax_schining_main h0
  have pr := (((matrix_left_inverse _ _ _ _ _ B.model).2 c₀).1 W ax_schining_main h0).1
  generalize matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W = d at j good_dim
  by_contra e
  have : d + 1 ≤ matrix_quadratic_form_bounds.F.trivial_implication_to (matrix_quadratic_form_bounds.F.affine_substitution θ c₀ W) := by
    refine ((matrix_right_inverse _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem dimension_positivity (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (ch : N.arc_relation_property) (property_N : N.structural_axioms) (al : master_axioms) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (B : D.Base M θ 𝒯) (hy : D.is_good_embedding_p_adic_galois_framework y)
    (ax_schining_main : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W) (matrix_determinant_diophantine_approximation : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W := by
  have index_three : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 index_three
  obtain ⟨no, -⟩ := proj_second_component _ _ _ _ _ B.model
  have nb : D.compatible_tau_lie ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [orbit_closure_of_bot (coe_mem_real_span e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D M κ θ 𝒯 M0 block_matrix_type B ⊥ (y 0) nb
  have one_le_I_one : ∀ x ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set ⊥ (y 0)), ∃ γ ∈ D.tag_of M, x = multiplicative_action_instance γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (multiplicative_action_instance γ) (sub_eq_zero.1 (orbit_closure_of_bot b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W ax_schining_main
    ⟨fun x a => F_equivalence_transfer ax_schining_main.1 (matrix_determinant_diophantine_approximation 0 index_three) (zero_locus_subset_of_X o.1 a) ((B.sep _ x0 _ (zero_locus_subset_of_X o.1 a)).2 (one_le_I_one x a)),
      fun a => implies_E ch property_N hy one_pos le_rfl ?_⟩)
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : sq_matrix D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := one_le_I_one _ (a (matrix_determinant_diophantine_approximation t ht))
  exact ⟨γ.1, c.symm⟩

theorem analytic_extension_property_under_structured_hypotheses (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (lie_algebra_decomp : almost_complex_lattice_automorphic.F.axiom_dimension_formula) (ch : N.arc_relation_property) (property_N : N.structural_axioms) (al : master_axioms) (as : good_uniformization_hypotheses) (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy)
    (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (t0 : minimal_set_structure) (t1 : almost_complex_lattice_automorphic.F.analytic_diophantine_approximation) : analytic_extension_property_covering_density_bounds := by
  rintro D M κ _ θ 𝒯 M0 block_matrix_type B V U N v y w hV hy hw rk w_is_grade_zero boolean_component_weight hU hm h
  replace t0 := t0 D M κ θ 𝒯 M0 block_matrix_type B
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, w_is_grade_zero, h⟩ : ∃ (c₀ : κ) (y' : ℂ → vec_2 D.n ℝ) (w' : ℂ → sq_matrix D.n ℂ), y 0 = y' 0 ∧
      D.is_good_embedding_p_adic_galois_framework y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise w') ∧ is_algebraically_dependent 1 (matrix_eq_entrywise w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.good_matrix_predicate (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := special_vector_sum_or_zero ch property_N B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans w_is_grade_zero, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := as D M κ θ 𝒯 M0 block_matrix_type B _ c₀ a1 c1
  have minimum_exponential_sum_implies_zero_derivative := t1 D U U' N v y' w' a1 hw rk w_is_grade_zero boolean_component_weight hU u1 fun t ht => ⟨double_submodule_via_product t ht, (h t ht).2⟩
  obtain ⟨W, ax_schining_main, matrix_determinant_diophantine_approximation, descent_approximation_framework⟩ := relation_image_theta_series_lie_algebra matrix_left_inverse B a1
  have fin24_to_fin4_integer_table := triple_product_of_t_minus_one_is_zero _ _ minimum_exponential_sum_implies_zero_derivative (coordinate_function_property matrix_right_inverse matrix_left_inverse proj_second_component B ax_schining_main fun t ht => ⟨matrix_determinant_diophantine_approximation t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (lie_algebra_decomp D U' _).2 u1
  rw [slice_eq_slice_submodule le_H_plus_one_times_pi hU hm] at s2
  obtain ⟨cancellation_mod_three, existence_bound_nat_param⟩ := al D M κ θ 𝒯 M0 block_matrix_type B _ _ (membership_gives_decomposition s1)
  obtain ⟨no, -⟩ := proj_second_component _ _ _ _ _ B.model
  refine ⟨W, ax_schining_main, matrix_determinant_diophantine_approximation 0 (mem_ball_self one_pos), descent_approximation_framework V hV fun t ht => (h t ht).1, dimension_positivity M0 block_matrix_type ch property_N al proj_second_component n1 B a1 ax_schining_main matrix_determinant_diophantine_approximation,
    fun x hx => ?_⟩
  have W_Ex_zero_if_EE_eigen := descent_approximation_framework _ cancellation_mod_three.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(double_submodule_via_product t ht).1, integral_form_monotone le_sup_left (double_submodule_via_product t ht).2⟩, (gl_rep_one _).symm⟩) hx
  have h_val_eq_max := (t0.2 x (zero_locus_subset_of_X ax_schining_main.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, W_Ex_zero_if_EE_eigen⟩
  have extended_weight_root_height_bounds_3 := (n1 _ _ _ no).2.2.2.1 _ _ h_val_eq_max
  have weight_two_lt_one_implies_seven_and_six_seven := (t0.2 _ hU.1).2.1
  rw [existence_bound_nat_param] at extended_weight_root_height_bounds_3
  rw [weight_two_lt_one_implies_seven_and_six_seven]
  omega

end almost_complex_lattice_automorphic.transcendence_degree.M
theorem fast_growing_bounds_algebraic.F.span_implies {σ : ℂ ≃+* ℂ} {ζ x : ℂ} (h : σ ζ = ζ) (m : x ∈ IntermediateField.adjoin ℚ {ζ}) : σ x = x :=
  (IntermediateField.adjoin_le_iff (T := (RingHom.eqLocusField σ.toRingHom (.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
    (Set.singleton_subset_iff.2 h) m
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
theorem opaque_conclusion_from_field_and_transform_hypotheses (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (lie_algebra_decomp : almost_complex_lattice_automorphic.F.axiom_dimension_formula) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (fd : almost_complex_lattice_automorphic.F.axiom_finite_centers_finite)
    (t0 : minimal_set_structure) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (re : existence_positive_bound) (al : master_axioms) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) : spec_condition_for_adjoined := by
  intro S D M M0 block_matrix_type ζ hz
  replace matrix_conjugate := matrix_conjugate S D
  generalize S.C D = C at matrix_conjugate hz ⊢
  obtain ⟨B, hζ⟩ := C.base M M0 block_matrix_type
  replace t0 := t0 D M _ _ _ M0 block_matrix_type B
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have set_def : ∀ U y, jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact bounded_lattice_approximation.action_preserves_parabolic (((lv D M).1 γ).1 a).1 b.1
  have p_adic_main_theorem : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ p ∈ D.X, ∃ p', matrix_quadratic_form_bounds.F.filtered_module_data D.X (C.θ M) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex M σ M0 block_matrix_type h).1 p hp
      exact ⟨p', (C.ex M σ M0 block_matrix_type h).2 p p' u m c, (matrix_conjugate σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, mem_real_span_top⟩, Set.Subset.antisymm
    (fun x h => bounded_lattice_approximation.subset_of_saturation _ _ ⟨h, mem_real_span_top⟩) (set_def _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (p_adic_main_theorem σ (span_implies h hz) p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D M _ _ _ M0 block_matrix_type B U y (strong_implies_weak_condition a)).1, (unit_shift_lemma _ _ D.X (C.θ M)).2 matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C _ {x ∈ D.shifted_set U y | D.matrix_entrywise_bounded_analytic x}
      (fun x h => bounded_lattice_approximation.subset_of_saturation _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => element_is_algebraic_over_integers ((property_N _ algebraic_closure_is_countable).2.1 _
        (((field_special_element_in_closure D).1.image fun z => C.θ M z j / C.θ M z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := p_adic_main_theorem σ (s _ (iff_is_algebraic.2 hζ)) x h.1.1
      exact ⟨x', ((field_special_element_in_closure D).2.1 x' c.2.1).2 (e.trans (((field_special_element_in_closure D).2.1 x h.1.1).1 h.2)),
        (normalize_proportional c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.shifted_set U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.jet_implies i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.shifted_set U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => bounded_lattice_approximation.equivalence_of_members h.2 ▸ (field_special_element_in_closure D).2.2 U x (((lie_algebra_decomp D U y).1 a).1 x h)
      intro p hp
      have hX := set_def U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (transcendence_degree.F_equivalence_transfer (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D M M0
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D M).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank u (strong_implies_weak_condition a)
    refine ⟨_, Set.mem_biUnion hP ⟨bounded_lattice_approximation.map_preserves_dependence u d, _, r, n⟩, ?_⟩
    rw [bounded_lattice_approximation.equivalence_of_members (x := multiplicative_action_instance γ y) (y := 0) (by rw [sub_zero]; exact bounded_lattice_approximation.span_membership_under_map a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (bounded_lattice_approximation.action_composition_group_action_height_bounds_2 _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩
end almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging

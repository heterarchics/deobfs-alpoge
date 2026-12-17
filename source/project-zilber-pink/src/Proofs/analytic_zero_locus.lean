import Proofs.eigenvalue_polynomial_lie

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_degree
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Metric Filter
open MvPolynomial (eval)
open matrix_quadratic_form_bounds (is_algebraically_dependent matrix_eq_entrywise valid_params_probabilistic_independence_bounds)

variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} {y : ℂ → vec_2 D.n ℝ}

theorem implies_E (ch : N.arc_relation_property) (property_N : N.structural_axioms) (h : D.is_good_embedding_p_adic_galois_framework y) {r : ℝ} (height_zero_real : 0 < r) (r1 : r ≤ 1) : ¬ (y '' ball 0 r).Countable := by
  intro c
  obtain ⟨h1, h2, t, ht, h3⟩ := h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.co D.y₀ (y t) = D.co D.y₀ (y 0) := funext fun i =>
    ((h1 i).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) (mem_of_superset (ball_mem_nhds 0 height_zero_real) fun s hs =>
        (c.image fun x => D.co D.y₀ x i).isTotallyDisconnected _ (Set.image_image _ _ _).ge
          ((convex_ball 0 r).isPreconnected.image _ ((h1 i).continuousOn.mono (ball_subset_ball r1))) ⟨s, hs, rfl⟩
            ⟨0, mem_ball_self height_zero_real, rfl⟩) ht
  obtain ⟨-, a, b⟩ := p_adic_lift_bound ch property_N x0 (h2 0 (mem_ball_self one_pos))
  exact h3 ((((property_N D).2.2 _ x0).2.2.2 _ _ a b).1 _ (e ▸ (p_adic_lift_bound ch property_N x0 (h2 t ht)).2.2))

theorem F_equivalence_transfer {V : Set (vec_2 D.n ℝ)} (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) V) {p q : vec_2 D.n ℝ} (hp : p ∈ V) (hq : q ∈ D.X)
    (e : valid_params_probabilistic_independence_bounds (θ p) (θ q)) : q ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := e
  refine ⟨hq, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := t hf
  have : eval (s • θ p) P = s ^ k * eval (θ p) P := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  exact (congrArg (eval · P) e).trans (this.trans (mul_eq_zero_of_right _ (hp.2 _ hf)))

theorem frac_ring_poly_relation_is_symmetric {a b : κ → ℂ} (h : valid_params_probabilistic_independence_bounds a b) : valid_params_probabilistic_independence_bounds b a :=
  h.elim fun s u => ⟨s⁻¹, inv_ne_zero u.1, by rw [u.2, inv_smul_smul₀ u.1]⟩
theorem gl_rep_one {n : ℕ} (x : vec_2 n ℝ) : multiplicative_action_instance 1 x = x := by simp [multiplicative_action_instance]
theorem zero_locus_subset_of_X {V : Set (vec_2 D.n ℝ)} (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) V) : V ⊆ D.X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ u => u.1

section
variable [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (vec_2 D.n ℝ)}

theorem relation_monotone_zero_level (B : D.Base 3 θ 𝒯) (hy : D.is_good_embedding_p_adic_galois_framework y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.jet_implies i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem special_vector_sum_or_zero (ch : N.arc_relation_property) (property_N : N.structural_axioms) (B : D.Base 3 θ 𝒯) (hy : D.is_good_embedding_p_adic_galois_framework y) : ∃ (c₀ : κ) (r : ℂ),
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

theorem relation_image_theta_series_lie_algebra (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (B : D.Base 3 θ 𝒯) (hy : D.is_good_embedding_p_adic_galois_framework y) : ∃ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W ∧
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

theorem coordinate_function_property (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (B : D.Base 3 θ 𝒯) (ax_schining_main : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W)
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

theorem orbit_closure_of_bot {n : ℕ} {x : vec_2 n ℝ} (a : x ∈ real_span_lie (⊥ : nat_le_mul_class n)) : x = 0 :=
  (Submodule.span_le (p := ⊥)).2 (Set.forall_mem_image.2 (by
    rintro _ rfl; exact funext fun _ => Rat.cast_zero)) a

theorem dimension_positivity (ch : N.arc_relation_property) (property_N : N.structural_axioms) (al : master_axioms) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (B : D.Base 3 θ 𝒯) (hy : D.is_good_embedding_p_adic_galois_framework y)
    (ax_schining_main : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W) (matrix_determinant_diophantine_approximation : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W := by
  have index_three : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 index_three
  obtain ⟨no, -⟩ := proj_second_component _ _ _ _ _ B.model
  have nb : D.compatible_tau_lie ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [orbit_closure_of_bot (coe_mem_real_span e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D 3 κ θ 𝒯 three_pos dvd_rfl B ⊥ (y 0) nb
  have one_le_I_one : ∀ x ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set ⊥ (y 0)), ∃ γ ∈ D.tag_of 3, x = multiplicative_action_instance γ (y 0) := by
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
end

theorem slice_eq_slice_submodule (le_H_plus_one_times_pi : F.gram_matrix_determinant) {U : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (hU : D.good_sequence_properties U x) (hm : D.product_height U x = D.sd x) :
    D.slice (D.minimal_sub_object x) x = D.slice U x := by
  have a := le_H_plus_one_times_pi D _ _ (membership_gives_decomposition hU)
  have b := (le_H_plus_one_times_pi D _ _ (membership_gives_decomposition a.2.2.2.2.1)).2.2.2.2.2.2.1
  have c : D.minimal_sub_object x ≤ U := sInf_le (s := {U | D.Sub U ∧ x ∈ real_span_lie U}) hU.2
  have d : D.slice (D.minimal_sub_object x) x ≤ D.slice U x := inf_le_inf_right _ (Submodule.span_mono (Set.image_mono c))
  exact Submodule.eq_of_le_of_finrank_eq d (b.trans (hm.symm.trans a.2.2.2.2.2.2.1.symm))

theorem auxiliary_main (le_H_plus_one_times_pi : F.gram_matrix_determinant) (lie_algebra_decomp : F.axiom_dimension_formula) (ch : N.arc_relation_property) (property_N : N.structural_axioms) (al : master_axioms) (as : good_uniformization_hypotheses) (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy)
    (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (t0 : F.spec_condition_b) (t1 : F.analytic_diophantine_approximation) : F.iterated_tower_bounds := by
  rintro D _ κ _ θ 𝒯 M0 block_matrix_type B rfl V U N v y w hV hy hw rk w_is_grade_zero boolean_component_weight hU hm h
  replace t0 := t0 D 3 κ θ 𝒯 M0 block_matrix_type B rfl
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
  obtain ⟨U', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := as D 3 κ θ 𝒯 M0 block_matrix_type B _ c₀ a1 c1
  have minimum_exponential_sum_implies_zero_derivative := t1 D U U' N v y' w' a1 hw rk w_is_grade_zero boolean_component_weight hU u1 fun t ht => ⟨double_submodule_via_product t ht, (h t ht).2⟩
  obtain ⟨W, ax_schining_main, matrix_determinant_diophantine_approximation, descent_approximation_framework⟩ := relation_image_theta_series_lie_algebra matrix_left_inverse B a1
  have fin24_to_fin4_integer_table := triple_product_of_t_minus_one_is_zero _ _ minimum_exponential_sum_implies_zero_derivative (coordinate_function_property matrix_right_inverse matrix_left_inverse proj_second_component B ax_schining_main fun t ht => ⟨matrix_determinant_diophantine_approximation t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (lie_algebra_decomp D U' _).2 u1
  rw [slice_eq_slice_submodule le_H_plus_one_times_pi hU hm] at s2
  obtain ⟨cancellation_mod_three, existence_bound_nat_param⟩ := al D 3 κ θ 𝒯 M0 block_matrix_type B _ _ (membership_gives_decomposition s1)
  obtain ⟨no, -⟩ := proj_second_component _ _ _ _ _ B.model
  refine ⟨W, ax_schining_main, matrix_determinant_diophantine_approximation 0 (mem_ball_self one_pos), descent_approximation_framework V hV fun t ht => (h t ht).1, dimension_positivity ch property_N al proj_second_component n1 B a1 ax_schining_main matrix_determinant_diophantine_approximation,
    fun x hx => ?_⟩
  have W_Ex_zero_if_EE_eigen := descent_approximation_framework _ cancellation_mod_three.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(double_submodule_via_product t ht).1, integral_form_monotone le_sup_left (double_submodule_via_product t ht).2⟩, (gl_rep_one _).symm⟩) hx
  have h_val_eq_max := (t0.2 x (zero_locus_subset_of_X ax_schining_main.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, W_Ex_zero_if_EE_eigen⟩
  have extended_weight_root_height_bounds_3 := (n1 _ _ _ no).2.2.2.1 _ _ h_val_eq_max
  have weight_two_lt_one_implies_seven_and_six_seven := (t0.2 _ hU.1).2.1
  rw [existence_bound_nat_param] at extended_weight_root_height_bounds_3
  rw [weight_two_lt_one_implies_seven_and_six_seven]
  omega

theorem witt_vector_filter_congruence (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (lie_algebra_decomp : F.axiom_dimension_formula) (al : master_axioms) (re : self_referential_property) (s_iota_equals_s_e_iota : def_finite_stratification) (monomial_inverse_map : def_integral_approximation_bound) (co : counting_bound_abc_analytic_foundation)
    (t0 : F.spec_condition_b) (t2 : F.iterated_tower_bounds) : spectral_data_statement := by
  intro D κ _ θ 𝒯 B V hV ε e0
  classical
  replace t0 := t0 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, valid_params_probabilistic_independence_bounds (θ p) (θ q) → D.neighborhood_set_construction q ⊆ D.neighborhood_set_construction p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, F_equivalence_transfer (d ▸ (al D 3 κ θ 𝒯 three_pos dvd_rfl B U x (membership_gives_decomposition c)).1.1) w b e⟩
  obtain ⟨c, PP, c0, re⟩ := re D
  choose 𝒞 s1 s2 using fun P => s_iota_equals_s_e_iota D P c c0
  choose L monomial_inverse_map using fun P => monomial_inverse_map D P c c0
  choose C co using fun a => co D 3 κ θ 𝒯 three_pos dvd_rfl B a V (ε / 2) hV (half_pos e0)
  obtain ⟨K, K1, K2⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ P ∈ PP, L P ≤ K := (PP.finite_toSet.image L).bddAbove.elim fun K h =>
    ⟨max 1 K, le_max_left _ _, fun P u => le_max_of_le_right (h ⟨P, u, rfl⟩)⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset D.cone_data_approximation_admissibility, ∀ P ∈ PP, ∀ a ∈ 𝒞 P, a ∈ A := ⟨PP.biUnion fun P => (s1 P).toFinset,
    fun P u a w => Finset.mem_biUnion.2 ⟨P, u, (s1 P).mem_toFinset.2 w⟩⟩
  refine ⟨(∑ a ∈ A, C a) * K ^ (ε / 2), fun r T S T1 hS hp hc => ?_⟩
  have iterated_tower_bounds : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  choose! q q_bracket_bound pm_identity ev_negation_identity using fun p (u : p ∈ S) => show ∃ q, valid_params_probabilistic_independence_bounds (θ p) (θ q) ∧ D.neighborhood_set_construction q = D.neighborhood_set_construction p ∧
      ∃ P ∈ PP, D.approximable_by_witness P c q by
    have a := zero_locus_subset_of_X hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (frac_ring_poly_relation_is_symmetric f)), P, d, e⟩
  choose! v boolean_component_weight using fun x (u : x ∈ S.image q) => show ∃ v : sq_matrix D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ a ∈ A, x ∈ a.set) ∧
      (∀ i j, |(v i j : ℝ)| ≤ K * T ^ 2) ∧ ∃ U N, D.good_sequence_properties U x ∧ D.product_height U x = D.sd x ∧ D.projection_structure_step_filtration_projection U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hS p u
    obtain ⟨P, bound_iterated, k_leq_R_bound⟩ := ev_negation_identity p u
    rw [← pm_identity p u] at a2 a_le_t_minus_invR_times_J_with_Q
    obtain ⟨U, c1, c2, abs_le_one_cases⟩ := ((t0.2 _ k_leq_R_bound.1).2.2 N).1 a_le_t_minus_invR_times_J_with_Q
    obtain ⟨v, d1, d2⟩ := monomial_inverse_map P U _ N k_leq_R_bound (membership_gives_decomposition c1) abs_le_one_cases
    exact ⟨v, ⟨F_equivalence_transfer hV a1 k_leq_R_bound.1 (q_bracket_bound p u), (t0.2 _ k_leq_R_bound.1).2.1.symm.trans a2, (s2 P _ k_leq_R_bound).imp fun a w =>
      ⟨hA P bound_iterated a w.1, w.2⟩⟩, fun i j => (d1 i j).trans (by have := K2 P bound_iterated; gcongr), U, N, c1, c2, abs_le_one_cases.1, d2⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt (s := A) (f := fun a => C a * (K * T ^ 2) ^ (ε / 2))
    (g := fun a => (((S.image q).filter (· ∈ a.set)).card : ℝ)) (by
      rw [← Finset.sum_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← mul_assoc, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      refine hc.trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := q_bracket_bound p u
        obtain ⟨s', a', b'⟩ := frac_ring_poly_relation_is_symmetric (q_bracket_bound p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((boolean_component_weight x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', c0_prime_bound, y, w, one_le_y_x, y2, rfl, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := co a _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, a_le_t_minus_invR_times_J_with_Q⟩ := boolean_component_weight x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((le_H_plus_one_times_pi D U x (membership_gives_decomposition a3)).2.2.2.2.2.2.2.2 N _ a_le_t_minus_invR_times_J_with_Q x a3.1).2 (membership_gives_decomposition a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := boolean_component_weight x' (Finset.mem_filter.1 c0_prime_bound).1
  have index_three : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have bound_iterated := kernel_membership_iff_stability le_H_plus_one_times_pi galois_gl_finite_fiber_3 a3 (((le_H_plus_one_times_pi D U _ (membership_gives_decomposition a3)).2.2.2.2.2.2.2.2 N _ ackermann_bound_by_A _ (one_le_y_x.2.1 0 index_three)).1 (h_zero_set_cover ▸ (h_self_of_nhds_2 0 index_three).2))
  obtain ⟨W, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := t2 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl V U N _ y w hV one_le_y_x y2 def_delta_weighted_term h_zero_set_cover ackermann_bound_by_A (((lie_algebra_decomp D U _).1 a3).1 _ bound_iterated)
    (((galois_gl_finite_fiber_3 D U _ (membership_gives_decomposition a3)).1 _ bound_iterated).2.trans (a_le_t_minus_invR_times_J_with_Q.trans (a1.2.1.trans (boolean_component_weight _ x1).1.2.1.symm))) h_self_of_nhds_2
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at delta_eq_difference h_main_implication
  exact ⟨p, u, W, delta_x_expansion_sum, F_equivalence_transfer delta_x_expansion_sum.1 delta_eq_difference (zero_locus_subset_of_X hV (hS p u).1) (frac_ring_poly_relation_is_symmetric (q_bracket_bound p u)), pm_identity p u ▸ h_main_implication⟩

end almost_complex_lattice_automorphic.transcendence_degree

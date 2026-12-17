import Proofs.theta_bound_finite_set
import Proofs.vanishing_ideal_zero_set
import Proofs.lie_algebra_span_density
import Proofs.automorphic_form_group_action
import Proofs.equivariant_point_transfer
import Proofs.bounded_poly_algebraic_roots
import Proofs.ackermann_iterate_monotone

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Q.H
open almost_complex_lattice_automorphic MvPolynomial fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex fast_growing_bounds_algebraic.B.separating_model_data fast_growing_bounds_algebraic.B.approx_pair_polynomial_approximation_bounds_2 Set gl_scaling_invariance
variable {D : data_bundle_almost_complex_lattice_automorphic} {r N k j : ℕ} {θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {Γ : Subgroup (gl_int D.n)} {η : ℂ}

theorem homogeneous_polynomial_eval (h : ∀ i, modular_form_structure D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    modular_form_structure D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, θ i ^ m i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => relation_additive_automorphic_form_group_action_relations) relation_zero_k fun m a => ?_
  have := generating_mul (k := 0) (f := fun _ => P.coeff m) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff m‖ ^ 2,
    fun _ _ _ => by simp⟩ (relation_finset_product Finset.univ fun i => relation_power_automorphic_form_group_action_relations (h i) (m i))
  rwa [zero_add, ← Finset.mul_sum, ← Finsupp.degree_eq_sum, show m.degree = j from
    by_contra fun n => mem_support_iff.1 a (p.coeff_eq_zero n)] at this
theorem integrality_level_monotone {σ : Type} {P : MvPolynomial σ ℤ} (h : spectral_gap_data k P) (l : k ≤ N) : spectral_gap_data N P := ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
theorem rho_commutes_with_smul : fast_growing_structure entropy_bound_function := ⟨fun _ _ h => J.abs_bound 20 (Nat.add_le_add_right h 9), fun R => (J.ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 6 9 R).trans (ack_mono_left _ (by decide))⟩
theorem make_tuple : growth_param_conditions (entropy_bound_function k) := le_trans (by decide) (J.power_99_le_ack_succ (m := 19) (i := 3) (by decide) (by decide) _)
theorem A_j_le_F (h : k ≤ N) : A j k ≤ A j N := (J.abs_bound 6).iterate j h
attribute [local irreducible] A entropy_bound_function
theorem equiv_preserves_unit_coordinate (b : growth_param_conditions N) {x x' : Fin r → ℂ} (e : Eqv base_scale_factor N () x () x') {i : Fin r} (h : x i = 1) : x' i = 1 := by
  have := e (X (i, ())) (C 1) (variable_satisfies (le_trans (by decide) b) _) (tower_exp_and_integral_bounds.constant_polynomial_valuation (basis_existence_decomposition.limit_coordinate_one b))
  rw [ev, ev, ev, ev, eval_X, eval_X, eval_C, eval_C] at this
  exact this.1 h
theorem truncate_below (b : growth_param_conditions N) (c : r + 1 ≤ N) (a : vanishing_ideal_cone_geometry N η) {P : MvPolynomial (Option (Fin r)) ℂ} (h : analytic_path_structure N P) :
    ∃ Q, analytic_path_structure (A 1 N) Q ∧ ∀ x, eval x Q = eval (fun o => o.elim η x) P := by
  have l : 1 ≤ N := le_trans (by decide) b
  have p1 : hermitian_complex_structure ℂ N fun (x : Fin r → ℂ) (o : Option (Fin r)) => o.elim η x := by
    rintro ⟨_ | i, _⟩
    · refine ⟨C η, tower_exp_and_integral_bounds.constant_polynomial_valuation a, fun _ => ?_⟩
      rw [ev, eval_C]; rfl
    · refine ⟨X (i, ()), variable_satisfies l _, fun _ => ?_⟩
      rw [ev, eval_X]; rfl
  have p2 : hermitian_complex_structure ℂ N fun v : Option (Fin r) → ℂ => eval v P := fun _ => by
    refine ⟨rename (fun i => (i, ())) P, rename_preserves_coeff_bound (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h, fun v => ?_⟩
    exact (eval_rename (fun i => (i, ())) (fun p : Option (Fin r) × Unit => v p.1) P).symm
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (holds_free_lattice_evaluation.to_mvpolynomial ℂ _ _ N b (((cardinality_of_function_space _).trans (Fintype.card_fin r)).trans_le (le_self_add.trans c))
    (((cardinality_of_function_space _).trans (by simp)).trans_le c)).2.2.2.2.1 ℂ _ _ p1 p2 ()
  exact ⟨rename (Prod.fst : Fin r × Unit → Fin r) Q, rename_preserves_coeff_bound (base_three_property_automorphism_valuation_transfer l) (fun _ _ e => Prod.ext e rfl) q_bracket_bound, fun x =>
    (eval_rename (Prod.fst : Fin r × Unit → Fin r) x Q).trans (pm_identity x).symm⟩
theorem modify_omega (b : growth_param_conditions N) (c : r ≤ N) (a : vanishing_ideal_cone_geometry (A 2 N) η) {P : MvPolynomial (Option (Fin r)) ℤ} (h : spectral_gap_data N P) :
    ∃ Q, analytic_path_structure (A 3 N) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P :=
  (truncate_below (tower_one_lower_bound b) (gl_scaling_invariance.ad (j := 1) b (base_three_property_automorphism_valuation_transfer c) (ring_hom_agreement_on_vanishing_elements b (by decide))) a (mv_poly_pred_monotone (analytic_homogeneous_polynomial_framework.shadowing_orbit_matrix_bounds.integer_poly_map_property b h) (base_three_property_automorphism_valuation_transfer le_rfl))).imp fun _ q =>
    ⟨mv_poly_pred_monotone q.1 A_composition_law_bounded_growth_height_transcendence.le, fun x => (q.2 x).trans (eval_map _ _ _)⟩
theorem alternating_bilinear_form_siegel_parabolic_covering {n κ R : ℕ} (b : growth_param_conditions R) (c : n ≤ R) (l : κ ≤ R) : saturation_set n κ (A 3 R) 1 * A 4 R ≤ A 9 R :=
  filter_mul_step b ((U.minimal_idempotent_structure.iterated_bound_succ _ _).trans ((ack_le_ack (by decide) (gl_scaling_invariance.ad (j := 6) b (gl_scaling_invariance.ad b (gl_scaling_invariance.ad b (A_monotone_lie_algebra_determinant_bounds (by decide)) (ring_hom_agreement_on_vanishing_elements b (by decide))) (base_three_property_automorphism_valuation_transfer l))
    (gl_scaling_invariance.ad b (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b (base_three_property_automorphism_valuation_transfer c) (ring_hom_agreement_on_vanishing_elements b (by decide))) (ring_hom_agreement_on_vanishing_elements b (by decide))))).trans_eq tower_law_A.symm)) (A_monotone_lie_algebra_determinant_bounds (by decide))
variable (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : B.efficient_domain_existence) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications)
include lv fr ho theta_specialization subgroup_finiteness_property_base n1
theorem height_one_spectrum_of_maximal {M s : ℕ} {ζ : ℂ} (submatrix_2 : D.n ≤ s) (M0 : 0 < M) (monomial_to_poly : presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ M (entropy_bound_function s) ζ)
    (extract_witness_from_existential_bounded_field_degree_framework : height_bounded_by D.L D.y₀ θ M ζ (saturation_set D.n (entropy_bound_function (entropy_bound_function s))) (entropy_bound_function (entropy_bound_function s))) (eq : subgroup_congruence_condition D.L D.y₀ θ M fun ω => entropy_bound_function (ω + s)) :
    finite_classification_bound D.L D.y₀ θ M fun b => entropy_bound_function^[12] (b + s) := fun Γ u v V c b z => by
  obtain ⟨d, d0, standard_derivative_on_ratfunc, up', -⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho (Γ := D.tag_of M) (u.trans v)
  obtain ⟨k, -, -, f1, -⟩ := monomial_to_poly.form
  choose φ p1 p2 using fun i => up' _ _ (f1 i)
  obtain ⟨φ, rfl⟩ : ∃ Θ : vec_2 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have w_is_grade_zero := fun y F h => pow_ne_zero k (d0 y F h)
  have l_fixes_vector_c : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → φ y = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have cn : ∀ W ⊆ D.X, span_membership_set D.L D.y₀ θ W = differential_matrix_data φ W := fun W w => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (w_is_grade_zero y F h), by rw [l_fixes_vector_c y F h, smul_smul, div_mul_cancel₀ _ (w_is_grade_zero y F h)]; exact e⟩,
      fun ⟨y, a, s, s0, e⟩ => (standard_derivative_on_ratfunc y (w a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero s0 (w_is_grade_zero y F h), by rw [e, l_fixes_vector_c y F h, smul_smul]; rfl⟩⟩
  have c0 : ∀ y ∈ D.X, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ span_membership_set D.L D.y₀ θ {y}, p x) ↔ ∀ s : ℂ, s ≠ 0 → p (s • φ y) := fun y a p => by
    rw [cn _ (singleton_subset_iff.2 a)]
    exact ⟨fun h s s0 => h _ ⟨y, rfl, s, s0, rfl⟩, by rintro h _ ⟨_, rfl, s, s0, rfl⟩; exact h s s0⟩
  have c1 : ∀ 𝒢, {y ∈ affine_set D.L D.y₀ | ∀ P ∈ 𝒢, ∀ x ∈ span_membership_set D.L D.y₀ θ {y}, eval x P = 0} = definable_by_bounded_degree_polynomials D.X φ 𝒢 := fun 𝒢 =>
    Set.ext fun y => and_congr_right fun a => forall₂_congr fun P _ => c0 y a _
  have cl : ∀ 𝒢, ring_like_structure_on_relation D.L D.y₀ (D.tag_of M) (definable_by_bounded_degree_polynomials D.X φ 𝒢) := fun 𝒢 => by
    refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (θ · B) (homogeneousComponent n P)}, ?_, Set.ext fun y =>
      and_congr_right fun a => ⟨fun h => ?_, fun h P p => (row_update_single P _).2 fun n l => (standard_derivative_on_ratfunc y a).elim fun F w => ?_⟩⟩
    · rintro _ ⟨P, -, n, -, rfl⟩
      exact ⟨_, homogeneous_polynomial_eval f1 (homogeneousComponent_isHomogeneous n P)⟩
    · rintro _ ⟨P, p, n, l, rfl⟩ F w
      have := (row_update_single P _).1 (h P p) n l
      rw [l_fixes_vector_c y F w, theta_series_lie_algebra.hom_preserves_smul (homogeneousComponent_isHomogeneous n P)] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (w_is_grade_zero y F w))
    · rw [l_fixes_vector_c y F w, theta_series_lie_algebra.hom_preserves_smul (homogeneousComponent_isHomogeneous n P)]
      exact mul_eq_zero_of_right _ (h _ ⟨P, p, n, l, rfl⟩ F w)
  have cast_vec_int_to_rat : ∀ W, ring_like_structure_on_relation D.L D.y₀ (D.tag_of M) W → ∃ 𝒢, W = definable_by_bounded_degree_polynomials D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := (extract_witness_from_existential_bounded_field_degree_framework _ le_rfl (u.trans v) W w).1; ⟨𝒢, e.trans (c1 𝒢)⟩
  have zc : ∀ N a W, growth_param_conditions N → r ≤ N → a ≤ N → polynomially_definable_set D.L D.y₀ θ a W → ∃ 𝒢, (∀ P ∈ 𝒢, analytic_path_structure (A 3 N) P) ∧ W = definable_by_bounded_degree_polynomials D.X φ 𝒢 := by
    rintro N a _ B c l ⟨η, ⟨P, p⟩, 𝓔, x, rfl⟩
    choose Q q_bracket_bound pm_identity using fun G : 𝓔 => modify_omega B c (analytic_homogeneous_polynomial_framework.shadowing_orbit_matrix_bounds.root_of_integer_poly_is_algebraic B p.1 (integrality_level_monotone p.2.1 l) p.2.2) (integrality_level_monotone (x _ G.2) l)
    exact ⟨range Q, forall_mem_range.2 q_bracket_bound, Eq.trans (by simp only [forall_mem_range, pm_identity, Subtype.forall]) (c1 _)⟩
  have le := s_leq_bound_function
  have matrix_right_inverse : entropy_bound_function s ≤ entropy_bound_function (b + s) := rho_commutes_with_smul.mono le_add_self
  have matrix_left_inverse := rho_commutes_with_smul.mono matrix_right_inverse
  have B : growth_param_conditions (entropy_bound_function (entropy_bound_function (b + s))) := make_tuple
  have unit_shift_lemma : b + s ≤ entropy_bound_function (entropy_bound_function (b + s)) := (le _).trans (le _)
  have pair_four_eq_neg_2 := (le _).trans matrix_left_inverse
  have K_difference_in_span : ∀ j, j ≤ 63 → A j (entropy_bound_function^[3] (entropy_bound_function (entropy_bound_function (b + s)))) ≤ entropy_bound_function^[12] (b + s) := fun j l =>
    (infl_bound_via_A rho_commutes_with_smul (n := 7) l _).trans (Function.iterate_add_apply entropy_bound_function 7 5 (b + s)).ge
  beta_reduce
  generalize entropy_bound_function^[12] (b + s) = E, entropy_bound_function (entropy_bound_function (b + s)) = R at matrix_left_inverse B unit_shift_lemma pair_four_eq_neg_2 K_difference_in_span ⊢
  have valuation_bounded_by_prime_power : ∀ j, j ≤ 18 → entropy_bound_function (A j R) ≤ entropy_bound_function^[3] R := fun j l => (rho_commutes_with_smul.mono (infl_bound_via_A rho_commutes_with_smul (n := 2) l R)).trans (Function.iterate_succ_apply' entropy_bound_function 2 R).ge
  have existence_of_dvr_extension : R ≤ entropy_bound_function^[3] R := (base_three_property_automorphism_valuation_transfer le_rfl).trans ((le _).trans (valuation_bounded_by_prime_power 0 (by decide)))
  generalize entropy_bound_function^[3] R = N at K_difference_in_span valuation_bounded_by_prime_power existence_of_dvr_extension
  have BN : growth_param_conditions N := B.trans existence_of_dvr_extension
  have rR := monomial_to_poly.card.trans pair_four_eq_neg_2
  obtain ⟨P₀, z0, integer_matrix_one, total_scale⟩ := monomial_to_poly.alg
  obtain ⟨𝒱, v1, rfl⟩ := zc R b V B rR (by omega) z
  obtain ⟨K, g1, -, g2⟩ := U.minimal_idempotent_structure.exists_countable_field_containing_elements holds_free_lattice_evaluation.pair_action_identity (tower_one_lower_bound (j := 3) B)
  rw [A_composition_law_bounded_growth_height_transcendence] at g1
  have az := analytic_homogeneous_polynomial_framework.shadowing_orbit_matrix_bounds.root_of_integer_poly_is_algebraic B z0 (integrality_level_monotone integer_matrix_one pair_four_eq_neg_2) total_scale
  obtain ⟨a1, a2, a3⟩ := (extract_witness_from_existential_bounded_field_degree_framework Γ u v _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (elem_pred_monotone az (A_monotone_lie_algebra_determinant_bounds (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := alternating_bilinear_form_siegel_parabolic_covering B (submatrix_2.trans (by omega)) matrix_left_inverse
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((valuation_bounded_by_prime_power 9 (by decide)).trans ((base_three_property_automorphism_valuation_transfer le_rfl).trans (K_difference_in_span 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, cancellation_mod_three, rfl⟩ := zc N _ S BN (rR.trans existence_of_dvr_extension) ((rho_commutes_with_smul.mono (gl_scaling_invariance.ad B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B o (base_three_property_automorphism_valuation_transfer matrix_left_inverse)) (base_three_property_automorphism_valuation_transfer (by omega)))).trans (valuation_bounded_by_prime_power 11 (by decide)))
    ((eq Γ u v S).1 _ s2)
  have ar := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension lv M0 u v
  obtain ⟨T, -, q⟩ := finite_tiling_existence lv theta_specialization subgroup_finiteness_property_base (normal_subgroup_invariance_conclusion lv fr) (fast_growing_bounds_algebraic.F.index lv M0) (Γ := Γ) (let ⟨_, T, t, h⟩ := fast_growing_bounds_algebraic.F.index (D := D) lv M0
    ⟨ar.1, T, t, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩) u (fast_growing_bounds_algebraic.F.p_adic_norm_formula lv)
  let := admissible_from_relation D.n
  have i : definable_by_bounded_degree_polynomials D.X φ 𝒱 ∩ definable_by_bounded_degree_polynomials D.X φ 𝒮 = definable_by_bounded_degree_polynomials D.X φ (𝒱 ∪ 𝒮) := Set.ext fun y =>
    ⟨fun h => ⟨h.1.1, fun P p => p.elim (h.1.2 P) (h.2.2 P)⟩, fun h => ⟨zero_set_antitone_in_polynomials subset_union_left h, zero_set_antitone_in_polynomials subset_union_right h⟩⟩
  have A_j_le_F : A 3 R ≤ A 3 N := A_j_le_F existence_of_dvr_extension
  have dX : complex_invariance (A 3 N) (· ∈ differential_matrix_data φ D.X) := by
    obtain ⟨𝓔, 𝓧, power_p_minus_one_in_closure, four_vector_interleave⟩ := monomial_to_poly.eqn
    have : ∀ {x x' : Fin r → ℂ}, Eqv base_scale_factor (A 3 N) () x () x' → ∀ P ∈ 𝓔 ∪ 𝓧,
        aeval (fun o => o.elim ζ x) P = 0 ↔ aeval (fun o => o.elim ζ x') P = 0 := fun e P p =>
      let ⟨_, a, b⟩ := modify_omega B rR az (integrality_level_monotone (power_p_minus_one_in_closure P p) pair_four_eq_neg_2); b _ ▸ b _ ▸ injectivity_outside_I (ring_hom_agreement_on_vanishing_elements BN (by decide)) e (mv_poly_pred_monotone a A_j_le_F)
    rw [← cn _ le_rfl, show span_membership_set D.L D.y₀ θ D.X = _ from four_vector_interleave]
    exact fun _ _ _ _ e h => ⟨fun P p => (this e P (.inl p)).1 (h.1 P p), h.2.imp fun P a => ⟨a.1, mt (this e P (.inr a.1)).2 a.2⟩⟩
  have matrix_to_complex := (eq Γ u v _).2 _ W w s1
  have inv_apply_2 := subset_inter ((orbit_monotone_connected_decomposition_group_action inter_subset_left).trans (q.inv c)) ((orbit_monotone_connected_decomposition_group_action inter_subset_right).trans (q.inv ((subgroup_finiteness_property_base D Γ ar).2.2.1 _ s1.1.1).1))
  rw [i] at matrix_to_complex inv_apply_2
  have determinant_explicit_formula := maximal_element_preserves_predicate cl cast_vec_int_to_rat q (tower_one_lower_bound BN) (base_three_property_automorphism_valuation_transfer (rR.trans existence_of_dvr_extension)) dX (fun P p => p.elim (fun p => mv_poly_pred_monotone (v1 P p) A_j_le_F) (cancellation_mod_three P)) inv_apply_2 matrix_to_complex
  rw [A_composition_law_bounded_growth_height_transcendence] at determinant_explicit_formula
  obtain ⟨𝒲, h_finset_exists⟩ := cast_vec_int_to_rat W (q.unit_conjugate w.1.1)
  have h_approx_bound_25 : W ⊆ D.X := h_finset_exists.le.trans (sep_subset _ _)
  refine ⟨?_, fun d x hx i j => ?_⟩
  · have g := def_dense_subspace_set (tower_one_lower_bound BN) (base_three_property_automorphism_valuation_transfer (rR.trans existence_of_dvr_extension)) determinant_explicit_formula (mem_insert _ _)
    rw [A_composition_law_bounded_growth_height_transcendence] at g
    have B' := tower_one_lower_bound (j := 25) BN
    obtain ⟨-, -, η, a1, -, -, a3, -⟩ := holds_free_lattice_evaluation.pair_action_identity _ {z | vanishing_ideal_cone_geometry (A 25 N) z} B' fun _ h => h
    have e : A 1 (A 25 N) ≤ A 1 (A 25 N) := le_rfl
    have e' : A 9 (A 25 N) ≤ E := A_composition_law_bounded_growth_height_transcendence.le.trans (K_difference_in_span 34 (by decide))
    choose H h1 h2 using fun q : {f ∈ vector_entries_in_subring φ W | analytic_path_structure (A 25 N) f} => fin_n_vector holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality a3 (R := E) ((gl_scaling_invariance.up (gl_scaling_invariance.ad B' e (base_three_property_automorphism_valuation_transfer le_rfl))).trans e')
      ((gl_scaling_invariance.up (filter_mul_step B' (A_factorial_bound B' e) (gl_scaling_invariance.up e))).trans e') q.2.2
    refine ⟨η, frame_e_is_root_of_cubic (elem_pred_monotone a1 ((gl_scaling_invariance.up e).trans e')), range H, forall_mem_range.2 h1, Eq.trans (Eq.trans ?_ (c1 {f ∈ vector_entries_in_subring φ W | analytic_path_structure (A 25 N) f}).symm)
      (by simp only [forall_mem_range, h2, Subtype.forall])⟩
    exact ((subset_of_ideal_containment h_approx_bound_25 le_rfl).trans (zero_set_antitone_in_polynomials fun _ => And.left)).antisymm ((zero_set_monotone_in_span g).trans ((special_set_monotone (vanishing_ideal_antitone h_finset_exists.le)).trans h_finset_exists.ge))
  · refine frame_e_is_root_of_cubic ?_
    rcases eq_or_ne (x j) 0 with o | o
    · rw [o, div_zero]; exact tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds ((ring_hom_agreement_on_vanishing_elements BN (by decide)).trans (K_difference_in_span 0 (by decide)))
    obtain ⟨y, one_le_y_x, t, t0, rfl⟩ := (cn W h_approx_bound_25).le hx
    have matrix_entry_bound_conjTranspose : W.Countable := by
      obtain ⟨n, group_span_via_action⟩ := subgroup_finiteness_property_base D Γ ar
      have e : is_irreducible_component_irreducible_component_dimension_3 D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_form D Γ) := by
        unfold is_irreducible_component_irreducible_component_dimension_3; rw [show ring_like_structure_on_relation D.L D.y₀ Γ = _ from funext fun W => propext (theta_specialization D Γ v W)]; rfl
      have e' : dim D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.dim D.X (good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_form D Γ) := by unfold dim irreducible_chain_indices; rw [e]; rfl
      have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
      have : Countable (gl_int D.n) := Units.val_injective.countable
      have one_le_I_one := group_span_via_action.1 y (h_approx_bound_25 one_le_y_x)
      have one_le_two_pow_nat : {J' | ∃ γ ∈ Γ, J' = multiplicative_action_instance γ y} ⊆ W := fun _ ⟨γ, g, e⟩ => q.inv w.1.1 ⟨γ, g, y, one_le_y_x, e⟩
      have positive_definite_preserved_by := w.1
      rw [e] at one_le_I_one positive_definite_preserved_by
      have k_times_Co_le : {J' | ∃ γ ∈ Γ, J' = multiplicative_action_instance γ y} ⊆ range fun γ => multiplicative_action_instance γ y := fun _ ⟨γ, _, e⟩ => ⟨γ, e.symm⟩
      refine (countable_range _).mono (Subset.trans (by_contra fun k => ?_) k_times_Co_le)
      have := ((n1 _ _ _ n).2.2.2.2 _ one_le_I_one).2 W positive_definite_preserved_by ⟨one_le_two_pow_nat, k⟩
      rw [← e', d] at this
      exact Nat.not_lt_zero _ this
    have := ((diophantine_approximation_and_covering.cardinality_bound_complex (tower_one_lower_bound (j := 14) BN) (S := fun x => x ∈ differential_matrix_data φ W ∧ x j = 1) (((cardinality_of_function_space _).trans (Fintype.card_fin r)).trans_le
      (base_three_property_automorphism_valuation_transfer (rR.trans existence_of_dvr_extension))) (fun _ x _ x' e h => ⟨determinant_explicit_formula _ _ _ _ e h.1, equiv_preserves_unit_coordinate (tower_one_lower_bound BN) e h.2⟩) (x := ((t • φ y) j)⁻¹ • t • φ y)
      ⟨⟨y, one_le_y_x, _, mul_ne_zero (inv_ne_zero o) t0, smul_smul _ _ _⟩, inv_mul_cancel₀ o⟩).2 ((matrix_entry_bound_conjTranspose.image fun y => (φ y j)⁻¹ • φ y).mono (by
        rintro _ ⟨⟨y, a, s, -, rfl⟩, e⟩
        exact ⟨y, a, congrArg (· • φ y) (eq_inv_of_mul_eq_one_left e).symm⟩))).1 (i, ())
    rw [div_eq_inv_mul]
    exact elem_pred_monotone this (A_composition_law_bounded_growth_height_transcendence.le.trans (K_difference_in_span 19 (by decide)))
theorem theta_bound_existence (h : existence_of_theta_zeta_configuration) : measure_minkowski_constructions := fun n L J M s m submatrix_2 M0 block_matrix_type l =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m submatrix_2 M0 block_matrix_type l; ⟨r, θ, ζ, a, b, c, height_one_spectrum_of_maximal (D := ⟨n, L, J, m⟩) lv fr ho theta_specialization subgroup_finiteness_property_base n1 submatrix_2.1 M0 a b c⟩

end fast_growing_bounds_algebraic.Q.H

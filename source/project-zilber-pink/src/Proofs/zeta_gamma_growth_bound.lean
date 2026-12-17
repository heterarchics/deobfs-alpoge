import Proofs.bounded_degree_hypothesis
import Proofs.scaled_factorization_equivariance
import Proofs.poly_growth_integrality

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Q.H
open almost_complex_lattice_automorphic MvPolynomial fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex fast_growing_bounds_algebraic.B.separating_model_data fast_growing_bounds_algebraic.B.approx_pair_polynomial_approximation_bounds_2 Set gl_scaling_invariance
variable {D : data_bundle_almost_complex_lattice_automorphic} {r N k j : ℕ} {θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {Γ : Subgroup (gl_int D.n)} {η : ℂ}

attribute [local irreducible] A entropy_bound_function
variable (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : B.efficient_domain_existence) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications)
include lv fr theta_specialization subgroup_finiteness_property_base
attribute [local instance] admissible_from_relation in
theorem existence_decomposition_finset {M s : ℕ} (M0 : 0 < M) (h' : witt_eval2_map_commute D.L D.y₀ Γ s) : ∃ T : Finset (gl_int D.n) × ℕ, equivariance_data Γ T.1 T.2 (ring_like_structure_on_relation D.L D.y₀ (Γ ⊓ D.tag_of M))
    (ring_like_structure_on_relation D.L D.y₀ Γ) (schneider_transcendence_height D.L D.y₀ (Γ ⊓ D.tag_of M)) (schneider_transcendence_height D.L D.y₀ Γ) (involutive_structure D.L D.y₀ (Γ ⊓ D.tag_of M)) (involutive_structure D.L D.y₀ Γ) := by
  classical
  have n : ∀ γ ∈ Γ, ∀ β ∈ Γ ⊓ D.tag_of M, γ * β * γ⁻¹ ∈ Γ ⊓ D.tag_of M := fun γ g β u => Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem g (Subgroup.mem_inf.1 u).1) (inv_mem g), fast_growing_bounds_algebraic.F.p_adic_norm_formula lv γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (h'.1 γ g)) β u.2⟩
  obtain ⟨i, h⟩ : ∃ i, witt_eval2_map_commute D.L D.y₀ (Γ ⊓ D.tag_of M) i := by
    obtain ⟨T, -, t⟩ := h'.2
    obtain ⟨-, T', -, t'⟩ := fast_growing_bounds_algebraic.F.index (D := D) lv M0
    obtain ⟨_, U, n1, shift_two, -, -, triple_product_cubic_bound⟩ := index_type_constructor (H := D.tag_of 1) (fun γ g => t γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv g)) fun γ g => t' γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv g)
    exact ⟨_, fun γ g => h'.1 γ g.1, U, le_rfl, fun γ g => (triple_product_cubic_bound γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv g)).imp fun _ a => ⟨a.1, n1 a.2, shift_two a.2⟩⟩
  have l : Γ ⊓ D.tag_of M ≤ Γ := inf_le_left
  generalize Γ ⊓ D.tag_of M = N at *
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.tag_of 1 := fun γ g => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := subgroup_finiteness_property_base D N (B.separating_model_data.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h)
  rw [← B.separating_model_data.definable_x lv theta_specialization h] at a b c
  refine ⟨(T.filter (· ∈ Γ), i ^ 2), matrix_entry_bound_conjTranspose lv theta_specialization subgroup_finiteness_property_base h, matrix_entry_bound_conjTranspose lv theta_specialization subgroup_finiteness_property_base h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => normal_subgroup_invariance_conclusion lv fr D N Γ i _ _ h l le n k, B.separating_model_data.action_preserves_membership lv theta_specialization h', good_tuple_structure_polynomial_representation_and_determinant_solvers.dense_set_propagation l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => sub_smul_eq_map_diag (B.separating_model_data.action_preserves_membership lv theta_specialization h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, double_submodule_via_product, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.exists_image_cover lv (le g) u1
    exact ⟨U', v1, v2 ▸ double_submodule_via_product.image _, Eq.trans (Subset.antisymm (by
      rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
      exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2, good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2, good_tuple_structure_polynomial_representation_and_determinant_solvers.action_inv_right]; rfl⟩) (by
      rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2, good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2, inv_inv]; exact good_tuple_structure_polynomial_representation_and_determinant_solvers.action_inv_right γ⁻¹ _⟩))
      (congrArg (jet_universe_contains_special_set N) v2)⟩
include ho n1
theorem iterate_bound_main (wronskian_growth_bound : pair_factorization_definitions.dependence_transfer_lemma) {M s : ℕ} {ζ : ℂ} (submatrix_2 : D.n ≤ s) (M0 : 0 < M) (fintype_index : witt_eval2_map_commute D.L D.y₀ Γ s)
    (monomial_to_poly : zeta_separation_structure D.L D.y₀ θ (Γ ⊓ D.tag_of M) (entropy_bound_function s) ζ) (extract_witness_from_existential_bounded_field_degree_framework : field_degree_height_bound D.L D.y₀ θ Γ ζ (saturation_set D.n (entropy_bound_function (entropy_bound_function s))) (entropy_bound_function (entropy_bound_function s)))
    (eq : least_set_intersection_property_fast_growing_bounds_algebraic D.L D.y₀ θ M fun ω => entropy_bound_function (ω + entropy_bound_function s)) : bounded_degree_with_algebraic_independence D.L D.y₀ θ Γ fun b => entropy_bound_function^[12] (b + s) := fun V c b z => by
  have v : Γ ≤ D.tag_of 1 := fun γ g => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (fintype_index.1 γ g)
  have ar := B.separating_model_data.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension fintype_index
  obtain ⟨T, q⟩ := existence_decomposition_finset lv fr theta_specialization subgroup_finiteness_property_base M0 fintype_index
  obtain ⟨d, d0, standard_derivative_on_ratfunc, up', -⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho (Γ := Γ ⊓ D.tag_of M) (inf_le_left.trans v)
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
  have cl : ∀ 𝒢, ring_like_structure_on_relation D.L D.y₀ (Γ ⊓ D.tag_of M) (definable_by_bounded_degree_polynomials D.X φ 𝒢) := fun 𝒢 => by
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
  have cast_vec_int_to_rat : ∀ W, ring_like_structure_on_relation D.L D.y₀ (Γ ⊓ D.tag_of M) W → ∃ 𝒢, W = definable_by_bounded_degree_polynomials D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := wronskian_growth_bound _ _ _ _ _ _ _ _ _ W monomial_to_poly le_rfl w; ⟨𝒢, e.trans (c1 𝒢)⟩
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
  obtain ⟨a1, a2, a3⟩ := (extract_witness_from_existential_bounded_field_degree_framework _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (elem_pred_monotone az (A_monotone_lie_algebra_determinant_bounds (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := alternating_bilinear_form_siegel_parabolic_covering B (submatrix_2.trans (by omega)) matrix_left_inverse
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((valuation_bounded_by_prime_power 9 (by decide)).trans ((base_three_property_automorphism_valuation_transfer le_rfl).trans (K_difference_in_span 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, cancellation_mod_three, eZ⟩ := zc N _ (jet_universe_contains_special_set (D.tag_of M) S) BN (rR.trans existence_of_dvr_extension) ((rho_commutes_with_smul.mono (gl_scaling_invariance.ad B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B o (base_three_property_automorphism_valuation_transfer matrix_left_inverse)) (base_three_property_automorphism_valuation_transfer pair_four_eq_neg_2))).trans (valuation_bounded_by_prime_power 11 (by decide)))
    ((eq Γ ar S).1 _ s2)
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
  have matrix_to_complex : supported_on_finset D.L D.y₀ Γ W (_ ∩ jet_universe_contains_special_set (D.tag_of M) S) := (eq Γ ar S).2 _ W w s1
  have inv_apply_2 := subset_inter ((orbit_monotone_connected_decomposition_group_action inter_subset_left).trans (q.inv c)) ((orbit_monotone_connected_decomposition_group_action inter_subset_right).trans (show galois_span Γ (jet_universe_contains_special_set (D.tag_of M) S) ⊆ jet_universe_contains_special_set (D.tag_of M) S by
    rintro _ ⟨γ, g, x, h, rfl⟩
    exact orbit_monotone_connected_decomposition_group_action (W := multiplicative_action_instance γ '' S) (fun _ ⟨y, a, e⟩ => q.inv ((subgroup_finiteness_property_base D Γ ar).2.2.1 _ s1.1.1).1 ⟨γ, g, y, a, e.symm⟩)
      ((good_tuple_structure_polynomial_representation_and_determinant_solvers.image_measure_invariance (fast_growing_bounds_algebraic.F.p_adic_norm_formula lv) (v g) S).le ⟨x, h, rfl⟩)))
  rw [eZ, i] at matrix_to_complex inv_apply_2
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
theorem main_hypothesis_statement_corollary (wronskian_growth_bound : pair_factorization_definitions.dependence_transfer_lemma) (h : main_zeta_property) : main_hypothesis_statement_fast_growing_bounds_algebraic := fun n L J M s m submatrix_2 M0 block_matrix_type l Γ fintype_index =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m submatrix_2 M0 block_matrix_type l Γ fintype_index
  ⟨r, θ, ζ, a, b, c, iterate_bound_main (D := ⟨n, L, J, m⟩) lv fr ho theta_specialization subgroup_finiteness_property_base n1 wronskian_growth_bound submatrix_2.1 M0 fintype_index a b c⟩

end fast_growing_bounds_algebraic.Q.H

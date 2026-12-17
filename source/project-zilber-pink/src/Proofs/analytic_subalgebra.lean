import Proofs.block_matrix_analytic_rank
import Proofs.analytic_embedding_existence
import Proofs.lie_algebra_normalizer_2

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.G
open Matrix MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic automorphic_transfer_framework.A augmented_filter_structure
open matrix_quadratic_form_bounds.F (proportional_entries_from theta_specialization ring_like_structure_on_relation is_irreducible_component_irreducible_component_dimension_3)
open theta_series_lie_algebra (chain_threshold_structure.mono chain_threshold_structure.tower_le_prod)
open almost_complex_lattice_automorphic.G (optional_eval_inverse hom inverse_smul analytic_at_aeval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem binomial_sum_inequality (gl_int_to_matrix_R : almost_complex_lattice_automorphic.G.parametric_solver_property) {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (m0 : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M) (b : D.Base M θ 𝒯)
    (c : group_action_analytic_solution.chart_data_structure D) {y₁} (hy : y₁ ∈ D.X) : ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧ (∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧
      matrix_inverse_data {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} (fun v => proportional_entries_from θ c₀ (c.pt v)) (fun v => D.filter_add_step (c.pt v)) (D.filter_add_step D.y₀) 1 := by
  obtain ⟨c₀, k, h, H, option_option_family_morphism, a, B, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := gl_int_to_matrix_R D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed b c y₁ hy
  refine ⟨c₀, k, h, g1, g2, eta2_over_eta3_cubed, fun y u v => ?_, isOpen_iff_mem_nhds.2 fun v u => Eventually.and (c.op.1.mem_nhds u.1)
    ((analytic_at_aeval (γ := fun v => θ (c.pt v)) (fun i => eta2_over_eta3_cubed i v u.1) h).continuousAt.eventually_ne u.2), _, inferInstance, some,
    fun v => optional_eval_inverse θ c₀ h (c.pt v), H, option_option_family_morphism, a, B, fun z u => ?_, fun v u => ?_⟩
  · have := integer_null_vector_existence_result _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  · obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := analytic_zeta_polynomial_dependence_result z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
    rw [← (c.bij.2 y one_le_y_x).2.1] at y2 h_zero_set_cover
    exact ⟨_, ⟨(c.bij.2 y one_le_y_x).1, y2⟩, h_zero_set_cover⟩
  obtain ⟨x0, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds⟩ := integer_null_vector_existence_result v u.1 u.2
  have r := fun i => (eta2_over_eta3_cubed i v u.1).div (eta2_over_eta3_cubed c₀ v u.1) x0
  exact ⟨⟨rfl, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, (one_mul _).trans (mul_one _).symm⟩, fun o => o.rec ((analytic_at_aeval (γ := fun v => proportional_entries_from θ c₀ (c.pt v)) r h).inv
    (show eval _ h ≠ 0 by rw [inverse_smul, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)) r, x1, c0_prime_bound, n_is_positive_choice_cardinality_bounds⟩
theorem submodule_countability {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (f := fun s : Finset V => Submodule.span ℚ (s : Set V)) fun U => IsNoetherian.noetherian U

theorem opaque_structural_consequence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (j : six_condition_conjunction_structure) (from_a : submodule_correspondence_property) (atlas : theta_series_lie_algebra.good_uniformization_hypotheses.finite_cover_existence_good_uniformization_hypotheses) (conjunction_of_three_props_analytic_derivations_and_algebraic_independence : almost_complex_lattice_automorphic.G.ultrafilter_limit_specialization) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework)
    (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) (w_is_grade_zero : countable_cover_property) (rel : product_zariski_membership) (as : property_growth_bound) : eventually_good_tower_exists := fun g =>
  chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (weighted_matrix_sum g) (brumerkraemer_bound a from_a weighted_matrix_sum al g)) (chain_threshold_structure.tower_le_prod (w_is_grade_zero g) (rel_zero_explicit_form a y rel g))) (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (as g) (atlas g))
    (chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (a.b.sym_sub_nonempty g)))) fun M m0 ⟨⟨⟨weighted_matrix_sum, al⟩, w_is_grade_zero, rel⟩, ⟨as, atlas⟩, ⟨c, h_main_conditions, h_mu_property⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b V hV => by
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨⟨hl_bound, monomial_to_poly⟩, q, -⟩ := weighted_matrix_sum r _ 𝒟 h3 B κ θ 𝒯 b
  have bound_n_H : ∀ p ∈ B.X r, ∀ z ∈ shifted_set (theta_series_lie_algebra.pair_well_formed g ⊥, ⊥) p, z = p := fun p hp z v => by
    obtain ⟨v1, v2⟩ := (orbit_under_symmetric_subspace a from_a 𝒟.symm hp).1 v
    obtain ⟨S, s1, s2⟩ := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
    exact Prod.ext (by rw [s2, show S = 0 by simpa [theta_series_lie_algebra.extend_scalars_submodule_theta_series_lie_algebra] using s1]; simp [theta_series_lie_algebra.corner_pair]) v2
  have e : ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) = ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) := funext fun W => propext
    (((q ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => (bound_n_H p (theta_series_lie_algebra.N.subset_X c u) z v).symm ▸ u))
  have e1 : is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) = is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) := by unfold matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3; rw [e]
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := w_is_grade_zero r _ 𝒟 h3 B κ θ 𝒯 b
  rw [matrix_quadratic_form_bounds.F.least_witness_exists, e1] at w_of_EE_identity
  rw [e, e1] at w_of_WEx_identity
  obtain ⟨G, -⟩ := character_extension_from_conjunction a x j g r M M B 1
  have : ∀ l : B.L r, ∃ m, ∀ z, compatible_tau_lie l z → product_height l z = m := fun l => (em (∃ z, compatible_tau_lie l z)).elim
    (fun ⟨z, n⟩ => ⟨_, fun _ n' => relation_determined_by_element a from_a n' n⟩) fun n => ⟨0, fun z u => (n ⟨z, u⟩).elim⟩
  choose mU hU using this
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := @submodule_countability
  have : Countable (matrix_quadratic_form_bounds.Lie (g + r)) := (LieSubalgebra.toSubmodule_injective).countable
  obtain ⟨-, -, 𝓗, hH, -, -, co, -⟩ := a.max_bound_bounded_arithmetic_instances_3_2 g r
  refine finite_cover_of_stratification a.G.f.smoothness_lifted_2 a.G.f.clifford_identities a.G.f.dimension_equals_height a.G.f.height_bound_implies_2 a.G.f.trans_degree_bound conjunction_of_three_props_analytic_derivations_and_algebraic_independence (pl := pi_type_subset) (π := pi_type_subset (0, B.D.y₀)) (ε := fromBlocks 1 0 0 0) (mU := mU)
    (exists_bounded_solution_with_divisibility := exists_bounded_solution_with_divisibility M ⊥) (compatible_tau_lie := compatible_tau_lie) (ws := shifted_set) (jet_universe_contains_special_set := jet_universe_contains_special_set M) (Ω := G.to_transfer_data.X) (pt := G.scaled_y0) monomial_to_poly
    (fun S => exists₂_congr fun l z => and_congr_right fun _ => and_iff_right (bot_le_lie_ideal a _)) w_of_EE_identity w_of_WEx_identity
    (fun l z n => hU l z n ▸ al r _ 𝒟 h3 B κ θ 𝒯 b l z n) (rel r _ 𝒟 h3 B κ θ 𝒯 b)
    ⟨_, fun p hp => ⟨((l1 g r B).1 ⊥ 𝒟.symm p hp).2.1, ?_⟩⟩ (fun _ _ => element_in_closure) (fun l p => (Set.countable_range
      fun t : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n => map_submodule_by_linear t.1 t.2 p).mono fun z u => ?_) G.op (fun _ => properties_conjunction G)
    (fun i v u => (constant_matrix_analytic _ (((hH _).1 (co M i.1)).1 _ u.1)).mul (constant_matrix_analytic _ ((binomial_sum_inequality x.gl_int_to_matrix_R m0 h3 b G.c group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace).elim
      fun _ ⟨_, _, h⟩ => h.2.2.1 i.2 _ u.2))) (fun y₁ hy => ?_) (fun W W' c₀ l z hW hW' subgroup_finiteness_property_base h0 n block_to_move_alt => ?_)
    (fun c₀ β Q n hβ hQ rk cl ne => ?_) hV
  · rintro _ ⟨γ, c1, δ, c2, z, abs_le_one_cases, rfl⟩
    obtain rfl := bound_n_H p hp z abs_le_one_cases
    obtain ⟨_, -, -, m, -⟩ := (trace_nonneg_from_posdef g r B).1 γ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l c1) δ (set_antitone_in_M x.lv _ h3 c2)
    obtain ⟨s, s0, d1⟩ := (((a.b.ps_val_galois g r M c _ h_mu_property).mem γ).1 c1).2 _ hp.1
    obtain ⟨s', s1, d2⟩ := (b.sep _ hp.2 _ (m z hp).1.2).2 ⟨δ, c2, rfl⟩
    exact ⟨(m z hp).1, s * s', mul_ne_zero s0 s1, funext fun i =>
      (congrArg₂ (· * ·) (congrFun d1 i.1) (congrFun d2 i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
  · obtain ⟨_, rfl, ⟨γ, -, δ, -, _, rfl, e⟩, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 (L.membership_X_r_iff u.1.1.1 u.1.2.1)) u.2
    exact ⟨(γ, δ), e.symm⟩
  · obtain ⟨⟨c₁, _⟩, n₁⟩ := Function.ne_iff.1 (monomial_to_poly.ne _ hy)
    replace n₁ := left_ne_zero_of_mul n₁
    obtain ⟨c₂, k, h, g1, g2, -, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := binomial_sum_inequality x.gl_int_to_matrix_R m0 h3 b G.c hy.2
    obtain ⟨L, -, -, 𝒞, f, block_to_move_alt⟩ := atlas r c₁
    have paired_weight_bracket_h_e_o : ∀ z : B.P r, eval (slice_by_index (theta_series_lie_algebra.co M) θ z) (.X (c₁, c₂) * rename (c₁, ·) h) =
        theta_series_lie_algebra.co M z.1 c₁ * θ z.2 c₂ * (theta_series_lie_algebra.co M z.1 c₁ ^ k * eval (θ z.2) h) := fun z => by
      rw [map_mul, eval_X, eval_rename, ← hom g1]; rfl
    refine ⟨(c₁, c₂), _, _, (isHomogeneous_X ℂ (c₁, c₂)).mul (g1.rename_isHomogeneous (f := (c₁, ·))), (paired_weight_bracket_h_e_o _).trans_ne
      (mul_ne_zero (mul_ne_zero n₁ (eta2_over_eta3_cubed _ hy.2 g2)) (mul_ne_zero (pow_ne_zero _ n₁) g2)), fun z _ n => left_ne_zero_of_mul (paired_weight_bracket_h_e_o z ▸ n), _,
      f.image fun Y => {v : group_action_analytic_solution.upper_triangle_function G.to_transfer_data | v ∘ .inl ∈ Y.U.Ω ∧ v ∘ .inr ∈ {v ∈ G.c.Ω | eval (θ (G.c.pt v)) h ≠ 0}}, fun v u n => ?_,
      Set.forall_mem_image.2 fun Y _ => ⟨fun v u => ⟨⟨Y.mu.mem _ u.1, u.2.1⟩, mul_ne_zero (Y.rat _ u.1).1
        (eta2_over_eta3_cubed _ (G.c.bij.1 _ u.2.1).1 u.2.2)⟩, ?_⟩⟩
    · rw [paired_weight_bracket_h_e_o] at n
      obtain ⟨Y, c1, c2⟩ := block_to_move_alt _ u.1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
      exact ⟨_, ⟨Y, c1, rfl⟩, c2, u.2, right_ne_zero_of_mul (right_ne_zero_of_mul n)⟩
    · exact (congrArg (matrix_inverse_data _ · _ _ _) (funext fun v => funext fun k => div_mul_div_comm _ _ _ _)).mp ((for_symmetric_group a j Y).height_prod_le analytic_zeta_polynomial_dependence_result)
  · obtain ⟨l', z', c1, c2, abs_le_one_cases, i, s, main_result_step_three, linear_bound_coefficient, main_result_final⟩ := fderiv_norm_bound a x j trace_nonneg_from_posdef m_divisible_by_three h_mu_property G m0 h3 b rfl monomial_to_poly hW hW' subgroup_finiteness_property_base h0 n block_to_move_alt
    rw [← hU l z n, ← c2]
    obtain ⟨q, η, R, d1, d2, d3⟩ := existence_of_analytic_factorization a x choice_q_H_pi_bound G c1
    have main_classification_result := main_result_final.self_of_nhds.1
    have D4_vec_mul_injective := (d3 _ main_classification_result.1 main_classification_result.2.2).1
    exact ⟨q, i, s, η ∘ s, R ∘ s, fun p hp w u => abs_le_one_cases (d2 p hp w u.1.1), ⟨main_result_step_three, D4_vec_mul_injective.1.comp main_result_step_three, fun p p' => (D4_vec_mul_injective.2 p p').comp main_result_step_three⟩, main_classification_result.1, linear_bound_coefficient,
      main_result_final.mono fun τ u => ⟨⟨u.1.2.1, (d3 _ u.1.1 u.1.2.2).2, d1 _⟩, u.2⟩⟩
  · have m := fun t u => properties_conjunction G (cl t u).1.1
    have jet_implies : matrix_quadratic_form_bounds.smooth_decay_condition fun t => to_lex_ordering (G.scaled_y0 (β t)) := differentiableOn_pi.1 fun t u =>
      (analytic_at_composition_analytic_subalgebras_and_matrix_constructions G (cl t u).1.1).differentiableAt.comp_differentiableWithinAt t (differentiableOn_pi.2 hβ t u)
    obtain ⟨l, c1, c2, abs_le_one_cases⟩ := as h3 r B κ θ 𝒯 b (fun t => G.scaled_y0 (β t)) c₀ ⟨⟨fun i => jet_implies (.inl i), fun t u => (m t u).1⟩,
      fun i => jet_implies (.inr i), fun t u => (m t u).2, ne⟩ fun t u => (cl t u).1.2
    exact ⟨l, c1, c2, fun b' h => hU l _ c1 ▸ abs_le_one_cases n b' (rank_preservation_under_analytic_family a x (fun t u => (m t u).2) jet_implies hQ (fun t u => (cl t u).2) rk) h⟩
theorem auxiliary_result_analytic_subalgebras_and_matrix_constructions (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (j : six_condition_conjunction_structure) (from_a : submodule_correspondence_property) (atlas : theta_series_lie_algebra.good_uniformization_hypotheses.finite_cover_existence_good_uniformization_hypotheses) : final_hypotheses_implies_dimension_formula :=
  fun conjunction_of_three_props_analytic_derivations_and_algebraic_independence trace_nonneg_from_posdef l1 choice_q_H_pi_bound m_divisible_by_three weighted_matrix_sum al w_is_grade_zero rel _ as _ => opaque_structural_consequence a x y j from_a atlas conjunction_of_three_props_analytic_derivations_and_algebraic_independence trace_nonneg_from_posdef l1 choice_q_H_pi_bound m_divisible_by_three weighted_matrix_sum al w_is_grade_zero rel as
end automorphic_transfer_framework.G

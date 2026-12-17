import Proofs.analytic_approximation_lift

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.J
open almost_complex_lattice_automorphic automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Matrix Metric MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds is_algebraically_dependent)
open theta_series_lie_algebra (pair_well_formed fixes_low_vectors chain_threshold_structure.mono chain_threshold_structure.tower_le_prod hom_preserves_smul)
open theta_series_lie_algebra.N (subset_X F_equivalence_transfer frac_ring_poly_relation_is_symmetric eval_monomial_eq)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {κ κ' S : Type} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (h3 : 3 ∣ M)
include a x₀ trace_nonneg_from_posdef l1 h3

theorem box_sum_over_finite_set (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {l : B.L r} {z : B.P r} (n : compatible_tau_lie l z) (s : shifted_set l z ⊆ closure_transfer_across_spans M 𝔲 z) :
    shifted_set l z ⊆ shifted_set (combined_lie_algebra 𝔲 z) z := by
  obtain ⟨⟨Ω, Φ, c1, c2, abs_le_one_cases, -, main_result_step_three, linear_bound_coefficient, -⟩, -⟩ := choice_q_H_pi_bound g r B l z n
  obtain ⟨n1, shift_two, -⟩ := ((l1 g r B).2 _ _).2 n
  have := product_type_countable (B := B) (r := r)
  have t := fun (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n) (h : fixes_low_vectors γ.1 ∧ γ.2 ∈ B.D.tag_of 3) => transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 witt_trunc_lift h.1 h.2 (shift_two n1)
  obtain ⟨_, ⟨γ, u, rfl⟩, v⟩ := m_divisible_by_three g r B _ Ω Φ ((fun γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n => map_submodule_by_linear γ.1 γ.2 '' shifted_set (combined_lie_algebra 𝔲 z) z) ''
    {γ | fixes_low_vectors γ.1 ∧ γ.2 ∈ B.D.tag_of 3}) c1 (c2.isConnected ⟨0, abs_le_one_cases⟩) linear_bound_coefficient (main_result_step_three.le.trans shift_two) ((Set.to_countable _).image _)
    (Set.forall_mem_image.2 fun γ u => ⟨_, _, (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 witt_trunc_lift _ (t γ u).1).1).1, (t γ u).2.1⟩)
    ⟨0, abs_le_one_cases, Filter.eventually_of_mem (c1.mem_nhds abs_le_one_cases) fun w m => let ⟨γ, u, δ, v, p, o, e⟩ := s (main_result_step_three.le ⟨w, m, rfl⟩)
      ⟨_, ⟨(γ, δ), ⟨theta_series_lie_algebra.bounded_element_satisfies_condition a.l u, set_antitone_in_M x₀.lv _ h3 v⟩, rfl⟩, p, o, e.symm⟩⟩
  replace v := (main_result_step_three.ge.trans v).trans (t γ u).2.1.le
  exact v.trans (joint_condition_transfer a l1 witt_trunc_lift (t γ u).1 (v n1) (t γ u).2.2.le).le

theorem top [Fintype κ] {c₀ 𝒯} (hg : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) {θ : vec_2 B.D.n ℝ → κ → ℂ} (n0 : ∀ y ∈ B.D.X, θ y ≠ 0)
    (M0 : 0 < M) {Θ : B.P r → κ' → ℂ} (monomial_to_poly : ∀ x ∈ B.X r, ∀ z ∈ B.X r, valid_params_probabilistic_independence_bounds (Θ x) (Θ z) ↔ z ∈ jet_universe_contains_special_set M (shifted_set (pair_well_formed g 𝔲, ⊥) x))
    (combine_tori : ∀ p ∈ B.X r, dim (B.X r) (theta_specialization Θ) (closure_transfer_across_spans M 𝔲 p) + Module.finrank ℚ 𝔲 = product_height (combined_lie_algebra 𝔲 p) p)
    (cl : ∀ W, ring_like_structure_on_relation (B.X r) (theta_specialization Θ) W → ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) W)
    (co : ∀ γ, fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, relation_structure (B.X r) (theta_specialization Θ) fun x z => x ∈ B.X r ∧ z = map_submodule_by_linear γ δ x)
    (ju : ∀ V (Z : theta_series_lie_algebra.poly_degree_bound_structure g r M 𝔲) (x : ℂ → B.P r), ring_like_structure_on_relation (B.X r) (theta_specialization Θ) V → is_good_embedding_p_adic_galois_framework x → (x 0).1 ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, compatible_tau_lie l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set l (x 0)) →
        is_algebraically_dependent (1 + product_height (l ⊓ combined_lie_algebra 𝔲 (x 0)) (x 0)) fun t => to_lex_ordering (x t)) → level_relation (B.X r) Θ (closure_transfer_across_spans M 𝔲) V (x 0))
    {PP c} (red : ∀ z ∈ B.X r, ∃ γ, fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, divisibility_structure PP c (map_submodule_by_linear γ δ z)) {Q : S → ℕ → B.P r → Prop}
    (hC : norm_bounded_by_p_adic_valuation_galois_2 (slice_by_index (theta_series_lie_algebra.co M) θ) 𝔲 PP c Q) (e : ℕ) {V} (hV : ring_like_structure_on_relation (B.X r) (theta_specialization Θ) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s (k N : ℕ) (Y : ℝ) (F : Finset (B.P r)), 1 ≤ Y → N ≤ Y → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (theta_specialization Θ) (closure_transfer_across_spans M 𝔲 p) = k ∧
      ∀ z ∈ shifted_set (pair_well_formed g 𝔲, ⊥) p, ∀ γ, fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, Q s ((N + 2) ^ (e + 1)) (map_submodule_by_linear γ δ z)) →
      (∀ p ∈ F, ∀ q ∈ F, valid_params_probabilistic_independence_bounds (Θ p) (Θ q) → p = q) → C * Y ^ ε < F.card → ∃ p ∈ F, level_relation (B.X r) Θ (closure_transfer_across_spans M 𝔲) V p := by
  classical
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c₀ 𝒯 hg
  have tr : ∀ γ, fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, ∀ W, ring_like_structure_on_relation (B.X r) (theta_specialization Θ) W → ring_like_structure_on_relation (B.X r) (theta_specialization Θ) (map_submodule_by_linear γ δ '' W) ∧
      (is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization Θ) W → is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization Θ) (map_submodule_by_linear γ δ '' W)) ∧
        dim (B.X r) (theta_specialization Θ) (map_submodule_by_linear γ δ '' W) = dim (B.X r) (theta_specialization Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.lie_algebra_padic _ _ _ _ (co γ i δ d)).2 W hW
    rw [show g_S_bound (fun x z => x ∈ B.X r ∧ z = map_submodule_by_linear γ δ x) W = map_submodule_by_linear γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (subset_X hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => transport_preserves_fiber_and_metric (γ := γ) (δ := δ) (x := x) (B := B) trace_nonneg_from_posdef l1 D.symm i d h
  obtain ⟨Γ, hΓ⟩ := graded_alg_hom_iterated.fin
  obtain ⟨T, t1, t2⟩ := finite_transversal (set_antitone_in_M x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := a.b.local_analytic_stratification g r M c₀ 𝒯 hg 𝔲 D
  let J := {i : (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n) × theta_series_lie_algebra.poly_degree_bound_structure g r M 𝔲 | i ∈ ((Γ : Set _) ×ˢ T) ×ˢ 𝒮 ∧ fixes_low_vectors i.1.1 ∧ i.1.2 ∈ B.D.tag_of 3}
  have : Fintype J := (((Γ.finite_toSet.prod t1).prod s0).subset fun _ h => h.1).fintype
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun i : J => theta_series_lie_algebra.N.existence_of_stabilized_subgroup a.G a.l graded_alg_hom_iterated i.1.2 i.2.2.1
  choose f f1 f2 using fun i : J => theta_series_lie_algebra.N.finite_homogeneous_polynomial_vanishing (slice_by_index (theta_series_lie_algebra.co M) θ) {z ∈ map_submodule_by_linear i.1.1.1 i.1.1.2 '' V | z.1 ∈ (Z i).Z}
  choose C hC using fun i : J => hC (f i) (ε / (e + 1 : ℕ)) (fun P m => (f1 i P m).1) (by positivity)
  refine ⟨|∑ i, C i| * 3 ^ ε, fun s k N Y F eigenvalue_condition_pullback h_lie_bracket h1 h2 h4 => ?_⟩
  obtain ⟨i, F', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := theta_series_lie_algebra.N.adic_cover_finite_subcover (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (ε / (e + 1 : ℕ))) C (fun i p => ∃ q ∈ B.X r,
      valid_params_probabilistic_independence_bounds (Θ p) (Θ q) ∧ product_height (combined_lie_algebra 𝔲 q) q = product_height (combined_lie_algebra 𝔲 p) p ∧ (map_submodule_by_linear i.1.1.1 i.1.1.2 q).1 ∈ (Z i).main_hypotheses_bundle_automorphic_transfer_framework_2 ∩ (Z i).Z ∧
        divisibility_structure PP c (map_submodule_by_linear i.1.1.1 i.1.1.2 q) ∧ Q s ((N + 2) ^ (e + 1)) (map_submodule_by_linear i.1.1.1 i.1.1.2 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := subset_X hV a1
    obtain ⟨W, bound_iterated, k_leq_R_bound⟩ := s1 _ m.1
    obtain ⟨card_le_two_pow_T, -, -, _, -, block_matrix_assembly⟩ := s2 W _ k_leq_R_bound
    obtain ⟨z, integer_matrix_one, total_scale⟩ : ∃ z ∈ shifted_set (pair_well_formed g 𝔲, ⊥) p, z.1 ∈ W.Z := ⟨(_, p.2), ⟨(((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (block_matrix_assembly.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => transfer_structure_congruence.probability_x B.e (B.π τ) p.2)
        (by ext i j; simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair])) (bounded_lattice_approximation.y_in (maps_into_E_X m))⟩, (block_matrix_assembly.self_of_nhdsWithin m.1).2⟩
    obtain ⟨power_p_minus_one_in_closure, -, four_vector_interleave⟩ := transfer_property_under_alpha a l1 D.symm m integer_matrix_one
    obtain ⟨γ, g1, δ, g2, eta2_over_eta3_cubed⟩ := red z power_p_minus_one_in_closure
    obtain ⟨⟨γ', analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary⟩, δ', main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := And.intro (hΓ γ g1).2 (t2 δ g2)
    obtain ⟨q_bracket_bound, -, pm_identity⟩ := mm _ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l existence_bound_lie_auxiliary) _ (set_antitone_in_M x₀.lv _ h3 esymm_small_valuation_identity_gaussian_sum_period_domain) z power_p_minus_one_in_closure
    have ev_negation_identity := one_point_weighted_sum_probabilistic_independence_bounds ⟨((γ', δ'), W), ⟨⟨analytic_zeta_polynomial_dependence_result, main_hypotheses_implication_lie_lattice_entry_bounds⟩, bound_iterated⟩, integer_null_vector_existence_result, secondary_hypotheses_implication⟩ _ existence_bound_lie_auxiliary _ ⟨card_le_two_pow_T integer_matrix_one.1, total_scale⟩
    refine ⟨⟨((γ', δ'), W), ⟨⟨analytic_zeta_polynomial_dependence_result, main_hypotheses_implication_lie_lattice_entry_bounds⟩, bound_iterated⟩, integer_null_vector_existence_result, secondary_hypotheses_implication⟩, _, q_bracket_bound, (monomial_to_poly p m _ q_bracket_bound).2 ⟨_, existence_bound_lie_auxiliary, _, esymm_small_valuation_identity_gaussian_sum_period_domain, z, integer_matrix_one, rfl⟩, pm_identity.trans four_vector_interleave, ?_⟩
    rw [← transitivity_of a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l existence_bound_lie_auxiliary) integer_null_vector_existence_result _ _ power_p_minus_one_in_closure]
    refine ⟨ev_negation_identity, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨eta2_over_eta3_cubed, a3 z integer_matrix_one γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity), mul_assoc,
        ← Real.mul_rpow (by positivity) (by linarith)]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le) (by positivity)
        (abs_nonneg _)) h4)
  choose! q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure pointwise_has_witness using double_submodule_via_product
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := i.2.2
  have predicate_from_base_condition := fun p m => h1 p (u1 m)
  obtain ⟨x, v1, v2, v3, bound_g_by_beta_J⟩ := hC i s (k + Module.finrank ℚ 𝔲) _ (F'.image fun p => map_submodule_by_linear i.1.1.1 i.1.1.2 (q p)) (Nat.one_le_pow _ _ (by omega))
    (Finset.forall_mem_image.2 fun p m => ⟨field_extension_rational_function_closure p m, fun P o => (f1 i P o).2 _ ⟨⟨_, F_equivalence_transfer hV (predicate_from_base_condition p m).1 (q_bracket_bound p m) (pm_identity p m), rfl⟩, (four_arg_typed_product p m).2⟩,
      by rw [(mm _ i_two_ge_one _ inv_gamma_mul_eq_one _ (q_bracket_bound p m)).2.2, ev_negation_identity p m, ← combine_tori p (subset_X hV (predicate_from_base_condition p m).1), (predicate_from_base_condition p m).2.1], pointwise_has_witness p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, index_three, bound_iterated⟩ := pm_identity p hp
        obtain ⟨b', k_leq_R_bound, card_le_two_pow_T⟩ := frac_ring_poly_relation_is_symmetric (pm_identity p' hp')
        rw [← inverse_cancels a i_two_ge_one i.1.1.2 (q_bracket_bound p' hp'), ← show _ = map_submodule_by_linear _ _ (q p') from e, inverse_cancels a i_two_ge_one _ (q_bracket_bound p hp), bound_iterated, smul_smul] at card_le_two_pow_T
        exact ⟨_, mul_ne_zero k_leq_R_bound index_three, card_le_two_pow_T⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ i_two_ge_one _ inv_gamma_mul_eq_one V hV).1
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩ := ju _ (Z i) x c1 v1 (e0 ▸ (four_arg_typed_product p m).1) (fun t o => by
    have k := f2 i _ (v3 t o)
    have y := implies_range_in_ball v1 t o
    obtain ⟨𝓕, one_le_y_x, y2⟩ := cl _ c1
    obtain ⟨j, h_zero_set_cover⟩ := Function.ne_iff.1 (n0 _ y.2)
    refine ⟨y2.ge ⟨y, fun f hf => ?_⟩, y.1, funext fun n => ?_⟩
    · obtain ⟨n, P, def_delta_weighted_term, -, rfl⟩ := one_le_y_x hf
      exact k P n def_delta_weighted_term fun T hT => (y2.le hT.1).2 _ hf
    have def_delta_weighted_term := (isHomogeneous_monomial (1 : ℂ) ((Z i).deg n)).sub (isHomogeneous_monomial 1 rfl)
    have h_self_of_nhds_2 : ∀ z : B.P r, slice_by_index (theta_series_lie_algebra.co M) θ z ∘ (·, j) = θ z.2 j • theta_series_lie_algebra.co M z.1 := fun z => funext fun _ => mul_comm _ _
    have := k _ _ (def_delta_weighted_term.rename_isHomogeneous (f := (·, j))) fun T hT => by
      rw [eval_rename, h_self_of_nhds_2, hom_preserves_smul def_delta_weighted_term, map_sub, ← eval_monomial_eq, ← eval_monomial_eq, hT.2.2, sub_self, mul_zero]
    rw [eval_rename, h_self_of_nhds_2, hom_preserves_smul def_delta_weighted_term, map_sub, ← eval_monomial_eq, ← eval_monomial_eq] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_zero_set_cover))) bound_g_by_beta_J
  obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := tr _ (theta_series_lie_algebra.units_inv a.l i_two_ge_one) _ (inv_mem inv_gamma_mul_eq_one) W w_of_EE_identity.1
  have pm := subset_X hV (predicate_from_base_condition p m).1
  refine ⟨p, u1 m, _, bound_iterated w_of_EE_identity, F_equivalence_transfer (bound_iterated w_of_EE_identity).1 ⟨_, w_of_WEx_identity, e0 ▸ inverse_cancels a i_two_ge_one _ (q_bracket_bound p m)⟩ pm (frac_ring_poly_relation_is_symmetric (pm_identity p m)),
    Set.image_subset_iff.2 fun z o => (W_cubed_zero o).elim fun z' h => ?_, W_Ex_zero_if_EE_eigen.trans k_leq_R_bound.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, inverse_cancels a i_two_ge_one _ (subset_X hV h.1)]
    exact h.1
  · obtain ⟨card_le_two_pow_T, -, block_matrix_assembly⟩ := mm _ (theta_series_lie_algebra.units_inv a.l i_two_ge_one) _ (inv_mem inv_gamma_mul_eq_one) z (subset_X w_of_EE_identity.1 o)
    have le_two_pow_T := (mm _ i_two_ge_one _ inv_gamma_mul_eq_one _ (q_bracket_bound p m)).2.2
    rw [e0] at le_two_pow_T
    have := And.intro (And.intro (combine_tori _ card_le_two_pow_T) (combine_tori z (subset_X w_of_EE_identity.1 o))) (And.intro (And.intro (combine_tori p pm) (combine_tori _ (subset_X w_of_EE_identity.1 w_of_WEx_identity)))
      (And.intro (h_val_eq_max z o) (ev_negation_identity p m)))
    omega
omit trace_nonneg_from_posdef l1 h3

theorem property_from_lb (y₀ : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (placeholder_lie_algebra_identities_and_trace_bounds_3 : finite_epsilon_approximation_property) (placeholder_lie_algebra_identities_and_trace_bounds_2 : approximation_transfer_property_automorphic_transfer_framework) : final_conclusion_conjunction := fun am trace_nonneg_from_posdef _ l1 m_divisible_by_three monomial_to_poly weighted_matrix_sum al two ju cn => by
  have key : ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∀ r 𝔲 (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲), 3 ∣ M → ∀ (B : augmented_filter_structure g) (κ : Type) [Fintype κ] (θ : vec_2 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (al g)) (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (monomial_to_poly g) (weighted_matrix_sum g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨monomial_to_poly, weighted_matrix_sum⟩, ju⟩ r 𝔲 D h3 B κ _ θ hl_bound hb => show (∀ V (ε : ℝ), ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (theta_specialization (slice_by_index D.θ θ)) (closure_transfer_across_spans M 𝔲 p) = k ∧
          theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_algebra_approximation_property 𝔲 N s.1 p.1 ∧ sc_reaches_class B.E N (B.shifted_value p) (B.shifted_value s)) → (∀ p ∈ F, ∀ q ∈ F, valid_params_probabilistic_independence_bounds (slice_by_index D.θ θ p) (slice_by_index D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, level_relation (B.X r) (slice_by_index D.θ θ) (closure_transfer_across_spans M 𝔲) V p) ∧ orbit_height_growth (B.X r) (slice_by_index D.θ θ) (closure_transfer_across_spans M 𝔲) (bound_predicate M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, divisibility_structure PP (min c₀ c₁) (map_submodule_by_linear γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => theta_series_lie_algebra.N.shrinking_constant_preserves_property c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.sl2_det_approx _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, q_bracket_bound, pm_identity⟩ := weighted_matrix_sum r 𝔲 D h3 B κ θ hl_bound hb
    have top_level_sigma_equals_base := fun S Q => top (S := S) (Q := Q) a x₀ trace_nonneg_from_posdef l1 h3 hg D hb.model.ne M0 (monomial_to_poly r 𝔲 D h3 B κ θ hl_bound hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ hl_bound hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((q_bracket_bound ⊤).1 W).1 h).1) pm_identity (ju r 𝔲 D h3 B κ θ hl_bound hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := mul_comm_le_mul_pow_add a l1 D.symm x₀ y₀ trace_nonneg_from_posdef two q
      refine (top_level_sigma_equals_base _ _ (main_approximation_theorem_integrality_and_diophantine_approximation a x₀ l1 D.symm q y₀ two (a.b.ps_val_galois g r M _ _ hg) hb fun β _ δ ε hε => counting_bound_product_set a x₀ l1 choice_q_H_pi_bound c0 hε placeholder_lie_algebra_identities_and_trace_bounds_3 placeholder_lie_algebra_identities_and_trace_bounds_2 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6, colon_bound_2⟩ := hF p m
      exact (nb _ s hs p (subset_X hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, bound_g_by_beta_J, height_one_spectrum_at_five, Nat.cast_le.2 (Nat.le_floor v6), colon_bound_2⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, and_le_E6 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (top_level_sigma_equals_base _ _ (approximation_property_from_uniform_estimate a l1 D.symm fun β _ δ ε hε => base_modular_form_count_bound c0 hε placeholder_lie_algebra_identities_and_trace_bounds_3 cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, bound_g_by_beta_J⟩ := hF p m
    obtain ⟨integer_matrix_one, total_scale, -⟩ := transfer_property_under_alpha a l1 D.symm (subset_X hV v) u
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
  exact ⟨fun g => chain_threshold_structure.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => chain_threshold_structure.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩

end automorphic_transfer_framework.J

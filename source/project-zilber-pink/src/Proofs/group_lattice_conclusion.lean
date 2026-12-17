import Proofs.lie_algebra_analytic_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem property_from_lb (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (ju : analytic_continuation_statement) (cons_vector_def : equivalence_invariance_statement) : cardinality_bound_from_separation := fun g =>
    chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (b.base_data_prop g) (b.spectral_dim_formula g)) (ju g)) (cons_vector_def g))
    fun M M0 ⟨⟨⟨⟨c, 𝒯, hg⟩, ha⟩, ju⟩, cons_vector_def⟩ r 𝔲 D g₁ r₁ V ε hV hε => by
  classical
  have graded_alg_hom_iterated := b.ps_val_galois g r M c 𝒯 hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨c₁, _, hg₁⟩ := (b.base_data_prop g₁).choose_spec.2 _ (b.base_data_prop g₁).choose_spec.1 dvd_rfl
  have c0 := lt_min hg.red.1 hg₁.red.1
  obtain ⟨Γ, hΓ⟩ := graded_alg_hom_iterated.fin
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := b.local_analytic_stratification g r M c 𝒯 hg 𝔲 D
  have := s0.fintype
  obtain ⟨N₀, property_N⟩ := symmetric_lie_extension_existence G l D.symm g₁ r₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ U (T : triplet_structure (g₁ + g + (r₁ + r))), module_finite_bound U T < B ∧ bilinear_rank U T < B := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  have fintype_instance : ∀ γ : Γ.filter fixes_low_vectors, fixes_low_vectors γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun (γ : Γ.filter fixes_low_vectors) (Z : 𝒮) => existence_of_stabilized_subgroup G l graded_alg_hom_iterated Z.1 (fintype_instance γ)
  choose C hC using fun x : (Γ.filter fixes_low_vectors × 𝒮) × Fin B × Fin B => analytic_path_existence_lie_extension_analytic G l k b M0 hg (ha r 𝔲 D)
    (measure_preserving_image_and_measure G b hg D (fintype_instance x.1.1) hV).1 (Z x.1.1 x.1.2) g₁ r₁ c0 hε x.2.1 x.2.2
  refine ⟨(∑ x, C x) * (1 + N₀ : ℕ) ^ ε, fun s hs' n N S height_bound_implications h1 h2 h3 => ?_⟩
  obtain ⟨γ₁, r1, r2⟩ := (l.orbit_decomposition_axioms_2 g₁ r₁).2.2.2.2.2.2 _ (fun τ h => (hg₁.red.2 τ h).imp fun _ => shrinking_constant_preserves_property c0 (min_le_right _ _)) s hs'
  rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul] at h3
  obtain ⟨x, S', t1, t2, sum_bounded_by_next_growth⟩ := adic_cover_finite_subcover C (fun x p => ∃ q ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (D.θ p) (D.θ q) ∧ multiplicative_action_instance x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).main_hypotheses_bundle_automorphic_transfer_framework_2 ∧
      bounded_element_condition (min c c₁) (multiplicative_action_instance x.1.1.1.1 q) ∧ multiplicative_action_instance x.1.1.1.1 q ∈ multiplicative_action_instance x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.good_dim (D.closure_transfer_across_spans (multiplicative_action_instance x.1.1.1.1 q)) = n ∧ ∃ 𝔥, good_sequence_properties 𝔥 (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance x.1.1.1.1 q)) ∧ spectral_gap_data 𝔥 ((1 + N₀) * N) ∧
        module_finite_bound (cons_bit 𝔥) (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance x.1.1.1.1 q)) = x.2.1 ∧ bilinear_rank (cons_bit 𝔥) (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔥 (combine_integrals (multiplicative_action_instance γ₁.1 s) T) → T ∈ D.closure_transfer_across_spans (multiplicative_action_instance x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := h1 p hp
    have m := subset_X hV a1
    obtain ⟨Y, bound_iterated, k_leq_R_bound⟩ := s1 p m
    obtain ⟨card_le_two_pow_T, -, -, _, -, block_matrix_assembly⟩ := s2 Y p k_leq_R_bound
    obtain ⟨-, n1, -, shift_two⟩ := ((l.orbit_stabilizer_axioms_2 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, q_bracket_bound, pm_identity⟩ : ∃ q ∈ shifted_set (pair_well_formed g 𝔲) p, q ∈ Y.Z :=
      ⟨_, shift_two.ge ⟨_, (block_matrix_assembly.self_of_nhdsWithin m).1, rfl⟩, (block_matrix_assembly.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := (l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => shrinking_constant_preserves_property c0 (min_le_left _ _)) q q_bracket_bound.1
    obtain ⟨γ', eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := (hΓ γ g1).2
    have existence_bound_lie_auxiliary := group_action_preserves_subset G l (bounded_element_satisfies_condition l integer_null_vector_existence_result) q_bracket_bound.1
    have main_hypotheses_implication_lie_lattice_entry_bounds : multiplicative_action_instance γ'.1 (multiplicative_action_instance (γ'⁻¹ * γ).1 q) = multiplicative_action_instance γ.1 q := by
      rw [← action_composition_group_action_height_bounds_2 G l (bounded_element_satisfies_condition l integer_null_vector_existence_result) analytic_zeta_polynomial_dependence_result q_bracket_bound.1, mul_inv_cancel_left]
    have secondary_hypotheses_implication := (D.sep p m _ existence_bound_lie_auxiliary).2 ⟨_, integer_null_vector_existence_result, q, q_bracket_bound, rfl⟩
    have esymm_small_valuation_identity_gaussian_sum_period_domain := one_point_weighted_sum_probabilistic_independence_bounds ⟨γ', Finset.mem_filter.2 ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩⟩ ⟨Y, bound_iterated⟩ _ integer_null_vector_existence_result q ⟨card_le_two_pow_T q_bracket_bound, pm_identity⟩
    rw [mul_inv_cancel_left] at esymm_small_valuation_identity_gaussian_sum_period_domain
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.closure_transfer_across_spans (multiplicative_action_instance γ.1 q) = multiplicative_action_instance γ.1 '' D.closure_transfer_across_spans p := by
      rw [((cons_vector_def r 𝔲 D V hV q q_bracket_bound.1).2 γ g1).2.1, ((cons_vector_def r 𝔲 D V hV p m).1 q q_bracket_bound.1 ((D.sep p m q q_bracket_bound.1).2 (element_in_closure _ q_bracket_bound))).1]
    obtain ⟨w_exists, d1, d2⟩ := property_N 𝔥 _ N a3 a_le_t_minus_invR_times_J_with_Q
    obtain ⟨δ, d3, -, D4_vec_mul_injective⟩ := (l.pair_product_compat g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨witness_action, complex_sum_bounded_by⟩ := exists_equivariant_conjugate G δ w_exists
    have derivation_six_is_zero := (d2 s hs' q q_bracket_bound.1).2 ⟨p, ((l.orbit_topology g r _ p n1).2.1 q q_bracket_bound).2.1.ge (y_in _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩⟩, ⟨Y, bound_iterated⟩), ⟨_, (hB (cons_bit witness_action) (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance γ.1 q))).1⟩,
      ⟨_, (hB (cons_bit witness_action) (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance γ.1 q))).2⟩), _, existence_bound_lie_auxiliary, secondary_hypotheses_implication, ?_⟩
    rw [main_hypotheses_implication_lie_lattice_entry_bounds, e1]
    refine ⟨esymm_small_valuation_identity_gaussian_sum_period_domain.1, g2, ⟨⟨_, F_equivalence_transfer hV a1 existence_bound_lie_auxiliary secondary_hypotheses_implication, main_hypotheses_implication_lie_lattice_entry_bounds⟩, esymm_small_valuation_identity_gaussian_sum_period_domain.2⟩, (measure_preserving_image_and_measure G b hg D g1 cl).2.2.trans a2, witness_action,
      D4_vec_mul_injective s hs' q q_bracket_bound.1 ▸ ((approx_trace_zero G l d3 complex_sum_bounded_by).2.2 _ derivation_six_is_zero.1).2.1 derivation_six_is_zero, counting_function_monotone_in_k ((approx_trace_zero G l d3 complex_sum_bounded_by).1 _ d1) (by nlinarith), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := group_action_preserves_subset G l (units_inv l g1) hT
    have f2 := action_inv_right G l (units_inv l g1) hT
    rw [inv_inv] at f2
    have l_fixes_vector_c := ((approx_trace_zero G l (units_inv l d3) (divisibility_symmetry δ complex_sum_bounded_by)).2.2 _ h.1).2.1 h
    rw [← f2, ← D4_vec_mul_injective s hs' _ f1, action_inv_right G l d3 (((l.pair_product_compat g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at l_fixes_vector_c
    obtain ⟨T', bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := (d2 s hs' _ f1).1 l_fixes_vector_c
    exact ⟨_, F_equivalence_transfer cl (ackermann_bound_by_A T' bracket_mul_vec_commute_phi.1 bracket_c_a_zero) f1 (frac_ring_poly_relation_is_symmetric ((D.sep _ f1 _ bracket_mul_vec_commute_phi.1).2 (element_in_closure _ bracket_mul_vec_commute_phi))), f2⟩) h3
  choose! q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product using t2
  obtain ⟨T, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := hC x _ r2 n _ (S'.image fun p => multiplicative_action_instance x.1.1.1.1 (q p)) (Nat.mul_pos (by omega) height_bound_implications)
    (Finset.forall_mem_image.2 four_arg_typed_product) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := pm_identity p hp
        obtain ⟨a', a2, a3⟩ := frac_ring_poly_relation_is_symmetric (pm_identity p' hp')
        rw [← action_inv_right G l (fintype_instance x.1.1) (q_bracket_bound p' hp'), ← show _ = multiplicative_action_instance _ (q p') from e, action_inv_right G l (fintype_instance x.1.1) (q_bracket_bound p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((cons_vector_def r 𝔲 D V hV p (subset_X hV (h1 p (t1 hp)).1)).1 _ (q_bracket_bound p hp) (pm_identity p hp)).2 (((cons_vector_def r 𝔲 D V hV _ (q_bracket_bound p hp)).2
    _ (fintype_instance x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (measure_preserving_image_and_measure G b hg D (fintype_instance x.1.1) hV).1 double_submodule_via_product (e ▸ ev_negation_identity p hp) triple_product_of_t_minus_one_is_zero u4 h_snd_bound))⟩
end theta_series_lie_algebra

import Proofs.matrix_mixing_variance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight)

namespace modular_lifting_step

theorem trunc_error_bound {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : saturation_set → ZMod (p ^ n)}
    {V : saturation_set → ℤ} (h : zmod_equidistribution_main s E V) :
    proper_analytic_action_data (truncated_composition_in_kernel p j ∘ E) ∧ probability_x (fun ω => (truncated_composition_in_kernel p j ∘ E) ω ≠ real_span_lie (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (reduction_injective_probabilistic_independence_bounds hj), (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero heq => kernel_nonzero ?_).trans h.2⟩
  simp only [Function.comp_apply, truncated_composition_in_kernel, real_span_lie] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end modular_lifting_step

theorem main_theorem_21 (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints_5 : parameter_constraints_lattice_approximation_construction)
    (h_indep_transform_2 : indep_loc_exists_transform) (h_dist_bound_13 : distance_bound_close_functions) : modular_lifting_step := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs from_membership _ hj hQ boolean_component_weight hR hB hsrc hY hper
  have ok := hs.ok
  have hL : bounded_height_framework.schanuel_constants_2.good_state_structure s := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.good_state_ae s ok
  obtain ⟨C₁, rfl, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.eventually_rat_approximation_step_good_regime_eventual_bounds_3 (C₀ := 10) hA le_rfl 2 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₂, rfl, h_vf_bound⟩ := bounded_height_framework.schanuel_constants_2.existence_of_good_approximant_probabilistic_independence_bounds (n := n) (C₀ := 10) hA le_rfl 3
    (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  have hcop := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1
    (bounded_height_framework.schanuel_constants_2.distance_bound_for_approximants_probabilistic_independence_bounds (n := n) (C₀ := 10) hA le_rfl 3 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))) s ok
  rw [bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good] at height_product_bound_height_invariance_and_dependence h_vf_bound
  have h_equiv_up : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (reduction_injective_probabilistic_independence_bounds hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.lam_ge_1.trans hL.J) two_ne_zero
  have h_compat_2 : s.lam ^ 138 ≤ s.J := (hL.two_pow_q_leq_C (by have := K.h_be_lower_bound; omega)).trans ok.2.2.1
  have h3 : R + s.lam * trace_norm_weight s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.lam_t_sq_bound, hL.lambda_power_antitone (show 2 < 3 by omega), hL.q_pow_ge_one 2]
  have hti : s.sc_inv_lam_pow_c 3 ≤ s.sc_inv_lam_pow_c 1 := hL.antitone_good_regime_parameter_bounds_3 (by omega)
  have h_bounded_by_one := hL.g_le_one 3
  have key : ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 k) →
      ∃ u, IsRat d u (R + s.lam * trace_norm_weight s ^ 2 + 2) (B + s.lam ^ 138) ∧
        bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h_good_regime hV
    rcases isEmpty_or_nonempty (product_dimension_structure 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, boolean_component_weight.mono (by nlinarith [mul_nonneg hL.lam_pos_parameter_bounds_inequalities.le (sq_nonneg (trace_norm_weight s))]) (by linarith [hL.q_pow_ge_one 138]),
        weight_exception_sum_bound.mono hper (by linarith [hL.sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 1]) fun p => isEmptyElim p⟩
    have one_point_weighted_sum_probabilistic_independence_bounds := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := h_indep_transform_2 (T := fun _ : saturation_set => ()) (modular_update_probability.loc_implies_indep_trivial one_point_weighted_sum_probabilistic_independence_bounds).symm h_good_regime.1
    set V' := loc_action g V
    have h_indep_trans : Indep V' Z := modular_update_probability.indep_of_measurable_right hind fun _ _ e => congrArg Prod.fst e
    have reindexed_loc : Loc V' := h_good_regime.1.loc_action g
    have hW : proper_analytic_action_data (coprimality_of_Z_up (x ∘ Z) V') := independent_shift_preserves_property (hsrc p₀).equiv_extension_preserves_injectivity (modular_update_probability.indep_of_measurable_right h_indep_trans.symm fun _ _ e => congrArg x e)
    have h_j_bound_2 : bounded_height_framework.schanuel_constants_2.choice_admissibility s Q := by
      have h_deep_component := (h_param_constraints_5 hs).2.2.2.2.2.2.2
      have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have nonvanishing_log_representation : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h_log_height_nonneg_2 (by exact_mod_cast hQ)
      have h_last_bound_4 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold bounded_height_framework.schanuel_constants_2.choice_admissibility
      nlinarith
    obtain ⟨v₁, hv₁, -, lift_congruence⟩ := height_product_bound_height_invariance_and_dependence s ok _ v R B hW h_j_bound_2 boolean_component_weight (by linarith [hL.q_pow_ge_one 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, val_eq_mod⟩ := h_vf_bound s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.lam_eq • gamma_condition (𝒮 p).W (coprimality_of_Z_up (x ∘ Z) V')) reindexed_loc hv₁
      (by linarith) (by linarith [hL.two_pow_q_leq_C (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine weight_exception_sum_bound.mono ((hper.tower_le_prod lift_congruence).tower_le_prod val_eq_mod) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨trunc_error_bound_2, h_trunc_error_bound⟩ := modular_lifting_step.trunc_error_bound hj hE
      have Z_satisfies_relation := h_dist_bound_13 ((h_base_point hs) p).1 hj (hsrc p) (hY p) hpd V' h_indep_trans
        (fun ω => by have := hV (g.1.symm ω); simp only [V', loc_action, Function.comp_apply]; linarith) _ trunc_error_bound_2 h_trunc_error_bound
      have h_tau_eq : (𝒮 p).core_morphism_map (b p ⊞₂ s.lam_eq • gamma_condition (𝒮 p).W (coprimality_of_Z_up (x ∘ Z) V')) =
          (𝒮 p).core_morphism_map (b p) ⊞₂ s.lam_eq • gamma_condition (A.res p.1) (coprimality_of_Z_up (x ∘ Z) V') := by
        rw [dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dense_embedding_data.localized_construction _ hW.1]
      rw [h_tau_eq] at hp₂
      have hb := shift_preserves_distance_orthogonal_shift_algebra (A.field_map p.1 v) (s.lam_eq • gamma_condition (A.res p.1) (coprimality_of_Z_up (x ∘ Z) V')) ((𝒮 p).core_morphism_map (b p))
        (s.lam_eq • gamma_condition (A.res p.1) (coprimality_of_Z_up (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).embedding_is_isometry] at Z_satisfies_relation
      have := dist_triangle (A.field_map p.1 w) ((𝒮 p).core_morphism_map (construct_equivariant_map Z x (b p) s.lam_eq V')) ((𝒮 p).core_morphism_map ((Y p).up n E))
      have := dist_triangle (A.field_map p.1 v₁) (A.field_map p.1 v ⊞₂ s.lam_eq • gamma_condition (A.res p.1) (coprimality_of_Z_up (x ∘ Z) V'))
        ((𝒮 p).core_morphism_map (b p) ⊞₂ s.lam_eq • gamma_condition (A.res p.1) (coprimality_of_Z_up (x ∘ Z) V'))
      change dist _ ((𝒮 p).core_morphism_map (construct_equivariant_map Z x (b p) s.lam_eq V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).core_morphism_map ((Y p) (truncated_composition_in_kernel p.1 j ∘ E))) ≤ _ at Z_satisfies_relation
      change dist _ ((𝒮 p).core_morphism_map ((Y p) (truncated_composition_in_kernel p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.nat_sum_power_bound (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : loc_action g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h_equiv_up reindexed_loc g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) := ⟨by have := s.sc_field_size_at_least_two n 10 k; omega⟩
  have h_good_regime := (bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.eventually_satisfies_good_regime_eventual_bounds (C₀ := 10) n le_rfl)) s ok k 0 from_membership
  obtain ⟨u, hu, lift⟩ := key _ h_good_regime fun ω => by
    have := ZMod.val_lt (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) 0 ω)
    rw [inv_apply_2, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ h_disjoint_surj_3 using bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.eventually_lift_to_zmod s ok h_good_regime
  have distance_bound_for_approximants_probabilistic_independence_bounds := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.tower_le_prod distance_bound_for_approximants_probabilistic_independence_bounds).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨trunc_error_bound_2, -⟩ := modular_lifting_step.trunc_error_bound hj (h_disjoint_surj_3 p)
  obtain ⟨g, rfl⟩ := conj' trunc_error_bound_2.1 hE.1 fun c => (trunc_error_bound_2.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ trunc_error_bound_2, (projection_idempotent_invariant g _).1]
  have := hp.1 _ (h_disjoint_surj_3 p)
  have := hp.2
  linarith

end bounded_height_framework.E.lattice_approximation_construction

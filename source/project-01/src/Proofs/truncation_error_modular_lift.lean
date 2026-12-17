import Proofs.matrix_mixing_variance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes normed_smul_metric_space
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz)

namespace modular_lifting_step

theorem trunc_error_bound {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)}
    {V : product_finite_type → ℤ} (h : zmod_equidistribution_main s E V) :
    proper_analytic_action_data (subgroup_map p j ∘ E) ∧ probability_x (fun ω => (subgroup_map p j ∘ E) ω ≠ real_span_lie (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (lift_map_is_injective hj), (modular_update_probability.prob_mono_modular_update_probability fun ω kernel_nonzero heq => kernel_nonzero ?_).trans h.2⟩
  simp only [Function.comp_apply, subgroup_map, real_span_lie] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end modular_lifting_step

theorem main_theorem_44 (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints : parameter_constraints_lattice_approximation_construction)
    (h_indep_transform_2 : indep_loc_exists_transform) (h_dist_bound_8 : distance_bound_close_functions) : modular_lifting_step := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs from_membership _ hj hQ ratio_le_sum_cross hR hB hsrc hY hper
  have ok := hs.ok
  have hL : bounded_height_framework_2.schanuel_constants_2.good_state_structure s := bounded_height_framework_2.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework_2.schanuel_constants_2.good_state_ae s ok
  obtain ⟨C₁, rfl, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework_2.schanuel_constants_2.eventually_rational_approximation_step (C₀ := 10) hA le_rfl 2 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, rfl, h_vf_bound⟩ := bounded_height_framework_2.schanuel_constants_2.existence_approximate_solution (n := n) (C₀ := 10) hA le_rfl 3
    (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  have hcop := bounded_height_framework_2.schanuel_constants_2.eventually_iff_forall_good.1
    (bounded_height_framework_2.schanuel_constants_2.frobenius_composition (n := n) (C₀ := 10) hA le_rfl 3 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))) s ok
  rw [bounded_height_framework_2.schanuel_constants_2.eventually_iff_forall_good] at height_product_bound_height_invariance_and_dependence h_vf_bound
  have h_equiv_up : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (lift_map_is_injective hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.lam_ge_1.trans hL.J) two_ne_zero
  have h_compat_2 : s.lam ^ 138 ≤ s.J := (hL.two_pow_q_le_C (by have := K.h_be_lower_bound; omega)).trans ok.2.2.1
  have h3 : R + s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.lam_t_sq_bound, hL.valuation_pow_lt_iff (show 2 < 3 by omega), hL.q_pow_ge_one 2]
  have hti : s.sc_inv_lam_pow_c 3 ≤ s.sc_inv_lam_pow_c 1 := hL.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (by omega)
  have h_bounded_by_one := hL.g_le_one 3
  have key : ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 k) →
      ∃ u, IsRat d u (R + s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 + 2) (B + s.lam ^ 138) ∧
        bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h_good_regime hV
    rcases isEmpty_or_nonempty (divisibility_constraints_full 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, ratio_le_sum_cross.mono (by nlinarith [mul_nonneg hL.lam_pos_parameter_bounds_inequalities.le (sq_nonneg (tower_monotonicity_hilbert_irreducibility_nullstellensatz s))]) (by linarith [hL.q_pow_ge_one 138]),
        almost_every_def.mono hper (by linarith [hL.sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 1]) fun p => isEmptyElim p⟩
    have morphism_evaluation_at_points := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := h_indep_transform_2 (T := fun _ : product_finite_type => ()) (modular_update_probability.local_variable_independent_of_trivial morphism_evaluation_at_points).symm h_good_regime.1
    set V' := loc_rename g V
    have h_indep_trans : Indep V' Z := modular_update_probability.indep_trans_left hind fun _ _ e => congrArg Prod.fst e
    have reindexed_loc : Loc V' := h_good_regime.1.loc_rename g
    have hW : proper_analytic_action_data (poly_aeval (x ∘ Z) V') := property_preserved_under_combination (hsrc p₀).bool_generator (modular_update_probability.indep_trans_left h_indep_trans.symm fun _ _ e => congrArg x e)
    have h_j_bound_4 : bounded_height_framework_2.schanuel_constants_2.choice_admissibility s Q := by
      have h_deep_component := (h_param_constraints hs).2.2.2.2.2.2.2
      have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have nonvanishing_log_representation : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h_log_height_nonneg_2 (by exact_mod_cast hQ)
      have h_last_bound_2 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold bounded_height_framework_2.schanuel_constants_2.choice_admissibility
      nlinarith
    obtain ⟨v₁, hv₁, -, lift_congruence⟩ := height_product_bound_height_invariance_and_dependence s ok _ v R B hW h_j_bound_4 ratio_le_sum_cross (by linarith [hL.q_pow_ge_one 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, val_eq_mod⟩ := h_vf_bound s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.s_eq_lam • algebraic_zeros_property (𝒮 p).W (poly_aeval (x ∘ Z) V')) reindexed_loc hv₁
      (by linarith) (by linarith [hL.two_pow_q_le_C (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine almost_every_def.mono ((hper.holds_for_and lift_congruence).holds_for_and val_eq_mod) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨trunc_error_bound_2, h_trunc_error_bound⟩ := modular_lifting_step.trunc_error_bound hj hE
      have of_target := h_dist_bound_8 ((h_base_point hs) p).1 hj (hsrc p) (hY p) hpd V' h_indep_trans
        (fun ω => by have := hV (g.1.symm ω); simp only [V', loc_rename, Function.comp_apply]; linarith) _ trunc_error_bound_2 h_trunc_error_bound
      have h_tau_eq : (𝒮 p).map_2 (b p ⊞₂ s.s_eq_lam • algebraic_zeros_property (𝒮 p).W (poly_aeval (x ∘ Z) V')) =
          (𝒮 p).map_2 (b p) ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) (poly_aeval (x ∘ Z) V') := by
        rw [dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_commutes_with_locus _ hW.1]
      rw [h_tau_eq] at hp₂
      have hb := shift_isometry (A.fiber_map_x p.1 v) (s.s_eq_lam • algebraic_zeros_property (A.res p.1) (poly_aeval (x ∘ Z) V')) ((𝒮 p).map_2 (b p))
        (s.s_eq_lam • algebraic_zeros_property (A.res p.1) (poly_aeval (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2] at of_target
      have := dist_triangle (A.fiber_map_x p.1 w) ((𝒮 p).map_2 (construct_equivariant_map Z x (b p) s.s_eq_lam V')) ((𝒮 p).map_2 ((Y p).up n E))
      have := dist_triangle (A.fiber_map_x p.1 v₁) (A.fiber_map_x p.1 v ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) (poly_aeval (x ∘ Z) V'))
        ((𝒮 p).map_2 (b p) ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) (poly_aeval (x ∘ Z) V'))
      change dist _ ((𝒮 p).map_2 (construct_equivariant_map Z x (b p) s.s_eq_lam V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).map_2 ((Y p) (subgroup_map p.1 j ∘ E))) ≤ _ at of_target
      change dist _ ((𝒮 p).map_2 ((Y p) (subgroup_map p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.nat_sum_power_bound (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : loc_rename g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h_equiv_up reindexed_loc g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) := ⟨by have := s.sc_lower_bound_sc_parameter_definitions n 10 k; omega⟩
  have h_good_regime := (bounded_height_framework_2.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework_2.schanuel_constants_2.eventually_condition (C₀ := 10) n le_rfl)) s ok k 0 from_membership
  obtain ⟨u, hu, lift⟩ := key _ h_good_regime fun ω => by
    have := ZMod.val_lt (coeff_in_W_of_sum_mem (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) 0 ω)
    rw [term_inv, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ h_disjoint_surj_2 using bounded_height_framework_2.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework_2.schanuel_constants_2.eventually_lift_to_zmod s ok h_good_regime
  have frobenius_composition := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.holds_for_and frobenius_composition).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨trunc_error_bound_2, -⟩ := modular_lifting_step.trunc_error_bound hj (h_disjoint_surj_2 p)
  obtain ⟨g, rfl⟩ := conj' trunc_error_bound_2.1 hE.1 fun c => (trunc_error_bound_2.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ trunc_error_bound_2, (canonical_projection_properties g _).1]
  have := hp.1 _ (h_disjoint_surj_2 p)
  have := hp.2
  linarith

end bounded_height_framework_2.E.lattice_approximation_construction

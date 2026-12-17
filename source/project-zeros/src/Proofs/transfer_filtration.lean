module

public import Proofs.quadratic_form_invariance

import Proofs.scaled_grid_lattice

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace scaled_grid_lattice

variable {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Γ : Type} [Group Γ] (a : group_action_on_matroid Γ M) (g : Γ)

theorem action_pairing_symmetry (x y : M.F) : inner_product_form (a.to_module_map g x) (a.to_module_map g y) = inner_product_form x y := preserves_inner_product _ _ x y

theorem graph_is_closed : closed_convex_cone_pair_with_fib {x : M.F × M.F | a.to_module_map g x.1 = x.2} := by
  refine ⟨map_preserves_zero_matroid_filtration_valuation _ _, fun c x x' (hx : a.to_module_map g x = x') => hx ▸ map_preserves_smul _ _ c x,
    fun x x' y y' (hx : a.to_module_map g x = x') (hy : a.to_module_map g y = y') => hx ▸ hy ▸ map_preserves_addition_matroid_filtration_valuation _ _ x y,
    isClosed_eq ((linear_map_is_isometry _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz => (commorphism_preserves_weighted_sum p _ _ _ (a.hom g) (a.is_pow_of_succ g Unit)).symm.trans
      (sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective]
  exact hz w hw

end scaled_grid_lattice

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j}

namespace valuation_lift_structure

variable (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : measurable_bdd_above_on_Ico p γ)

open scaled_grid_lattice

include h hG

theorem transfer_map_on_filtration (g : transfer_structure_congruence p j) {c : eventually_basis_fixing_subgroup p} (hc : ∀ a, c.1 (reduce_mod_p_probabilistic_independence_bounds_3 a) = reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a)) {d : finsupp_zmod_p p}
    (hd : d ≠ 0) :
    O.T.b.to_module_map g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 => hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.valuation_lift _ hd, O.valuation_lift _ hcd, O.T.h_module_map_compat g _ (property_span h hG d)]
  refine (O.T.limit_respects_eventual_equality (property_span h hG (c.1 d)) ?_).symm
  filter_upwards [eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g, span_eventually_le_truncation d] with n hn hB
  rw [scalar_action_homomorphism_evaluation, scalar_action h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r => by rw [← map_smul, c.1.injective.eq_iff]

theorem transfer_fixes_homology_class {g : transfer_structure_congruence p j} {i : ℕ} (hg : eventually_identity_linear_equiv_subgroup.tendsto_to_zero_transverse_tendsto g i) {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ)
    (hi : vanishes_on_low_degree_basis p i φ) : O.T.b.to_module_map g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, hy⟩ := exists_disjoint_complement_level_set h hG hφ hi
  rw [O.h_val_lift_eq φ hφ, O.T.group_action_commutes_with_limit, scalar_action_homomorphism_evaluation, hy _ _ (renaming_hom_preserves_renaming even_embedding zmod_card_ge_two hg) hI.symm]

theorem valuation_nonneg_on_filtration (g : transfer_structure_congruence p j) (i : ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    0 ≤ inner_product_form (O.low_truncation_spectral_lift_constructions g i) (O.Z.F 1 d) := by
  have coeff_zero_ne := up_embedded_null_and_separated h hG (endo_coeff_nonzero g i)
  have hw := up_embedded_norm_squared h hG (endo_coeff_nonzero g i)
  have key : ∀ᶠ n in atTop, dist (lift_to_module_element G g ((Finset.range n).erase i)) (mf_truncation G n) = √(j * log_ratio_expr η) ∧
      dist (lift_to_module_element G g ((Finset.range n).erase i)) (select_good_mf G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * log_ratio_expr η) := by
    filter_upwards [eventually_decomposition_erase h hG g i, eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g, eventually_gt_atTop i,
      span_eventually_le_truncation d] with n hV hn hi hB
    set x := lift_to_module_element G g ((Finset.range n).erase i)
    have h0 : inner_product_form (G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i))) x = 0 := inner_orthogonal_complement_zero coeff_zero_ne.1 (membership_implies_property_scaled_grid_lattice coeff_zero_ne.2) (filter_membership_erase_index h hG g i _)
    have hxx : norm_from_origin x ^ 2 = n * (j * log_ratio_expr η) - j * log_ratio_expr η := by
      have h_exp_v_ge_one := self_evaluation_formula h hG (G := G) n; rw [norm_sq_eq_sq_norm, hV, norm_sq_expansion, h0, hw] at h_exp_v_ge_one; linarith
    have hxV : inner_product_form x (mf_truncation G n) = norm_from_origin x ^ 2 := by
      rw [hV, (convex_hull_of_two_points (G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, inner_symm_normed_cone_structure, h0, norm_sq_eq_sq_norm, zero_add]
    have hsum : (n - 1 : ℝ) * (j * log_ratio_expr η) ≤ inner_product_form (select_good_mf G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (pairing_finset_sum _ _ _)
      rw [Finset.sum_congr rfl fun l hl => pairing_up_lift_eq_j_times_eta h hG hB (endo_coeff_nonzero g l)
        (hn.2 l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [dist_sq_expansion_normed_cone_structure, hxx, span_discriminant_formula h hG hd hB, inner_symm_normed_cone_structure]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_expansion_normed_cone_structure, hxV, ← norm_sq_eq_sq_norm (mf_truncation G n), self_evaluation_formula h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * log_ratio_expr η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.low_truncation_spectral_lift_constructions g i) _ ≤ _ from O.valuation_lift d hd ▸
    O.T.distance_inequality_preserved_in_limit (erase_index_monotonicity h hG g i) (property_span h hG d) (key.mono fun _ hn => hn.2)) 2
  rw [dist_sq_expansion_normed_cone_structure, show norm_from_origin (O.low_truncation_spectral_lift_constructions g i) = _ from O.T.norm_sq_of_shifted_projection (erase_index_monotonicity h hG g i)
    (key.mono fun _ hn => hn.1), O.quadratic_form_of_ZF_equals_log_p h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith

include hγ

theorem morphism_act_step_compat (g : transfer_structure_congruence p j) {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    O.T.b.to_module_map g (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 a)) = O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a)) := by
  obtain ⟨c, hc⟩ := endo_factors_through_coeff g
  obtain ⟨n, hn⟩ := (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).exists
  have hcone := O.Z.pairing_membership_transfer O.Z (graph_is_closed O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (reduce_mod_p_probabilistic_independence_bounds_3 a) ha
  · exact fun d hd => O.transfer_map_on_filtration h hG g hc (by rintro rfl; exact hd (by simp [support_bounded_by_range_probabilistic_independence_bounds_3]))
  · intro φ hφ over_field
    show O.T.b.to_module_map g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    rw [continuous_functional_invariant_under_shift hn hc over_field]
    exact O.transfer_fixes_homology_class h hG hn hφ over_field

theorem valuation_nonneg_under_limit_condition {i : ℕ} {u : W.M.F} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) even_embedding i) u)
    (hz : ∀ d, ¬ support_bounded_by_range_probabilistic_independence_bounds_3 p i d → ∀ᶠ n in atTop,
      inner_product_form (mf_truncation G n) u ≤ inner_product_form (select_good_mf G (Submodule.span (ZMod p) {d}) n) u)
    {d : finsupp_zmod_p p} (hd : d ≠ 0) : 0 ≤ inner_product_form (O.Z.F γ d) (O.to_onnf_abbrev u) := by
  have hcone := O.Z.parallel_set (halfspace_is_closed_cone O.T.mass (O.to_onnf_abbrev u)) i ?_ ?_ hγ
  · rw [inner_symm_normed_cone_structure]; exact hcone.1 d hd
  · exact fun d' hd' =>
      O.nonneg_bilinear_under_dominated_growth h hG (by rintro rfl; exact hd' (by simp [support_bounded_by_range_probabilistic_independence_bounds_3])) (hz d' hd')
  · intro φ hφ over_field
    show 0 ≤ inner_product_form (O.to_onnf_abbrev u) (O.Z.H 1 φ)
    rw [O.h_val_lift_eq φ hφ]
    obtain ⟨I, hdisj, w_mem⟩ := exists_disjoint_complement_level_set h hG hφ over_field
    have h0 : inner_product_form u (eventually_vanishing_lift D η l G φ) = 0 :=
      (inner_symm_normed_cone_structure _ _).trans (inner_disjoint_support_zero hdisj.symm (support_and_finset_coverage h hG hφ).1 w_mem hu)
    exact h0 ▸ O.bilinear_form_monotone_under_O u (eventually_vanishing_lift D η l G φ)

theorem u0_lower_bound {i : ℕ} {u : W.M.F} (hu : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding i)) u) {d : finsupp_zmod_p p}
    (hd : d ≠ 0) :
    0 ≤ inner_product_form (O.Z.F γ d) (O.to_onnf_abbrev u) := by
  refine O.valuation_nonneg_under_limit_condition h hG hγ (hu.indep_implies_determined (depends_on_projection _)) (fun d' hd' => ?_) hd
  obtain ⟨a, rfl⟩ := coeff_map_surjective_scaled_grid_lattice (j := j) d'
  obtain ⟨g, hga, ideal_restriction_norm_bound⟩ := exists_endo_with_prescribed_coeff_scaled_grid_lattice_3 hd'
  filter_upwards [eventually_evaluation_agreement h hG (level_set_orthogonal_to_truncation ideal_restriction_norm_bound hu)] with n hn
  exact hga ▸ hn.1.ge

theorem valuation_nonneg_vanishing_condition {g : transfer_structure_congruence p j} {i : ℕ} {u : W.M.F} (hu : (mk_pair_via_embedding even_embedding g i).is_pull_family u)
    (hz : ∀ᶠ n in atTop, ∀ term_index_type ≤ supported_submodule_probabilistic_independence_bounds_3 p n, inner_product_form (select_good_mf G term_index_type n) u = 0) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    0 ≤ inner_product_form (O.Z.F γ d) (O.to_onnf_abbrev u) := by
  obtain ⟨n, hn, hi⟩ := ((eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).and (eventually_gt_atTop i)).exists
  refine O.valuation_nonneg_under_limit_condition h hG hγ (trunc_support_in_large_set hn hi hu) (fun d' _ => ?_) hd
  filter_upwards [hz, span_eventually_le_truncation d'] with m hm hB
  rw [← bottom_equals h hG, hm _ bot_le, hm _ hB]

theorem valuation_zero_on_filtration (g : transfer_structure_congruence p j) (i : ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (O.G' (no_bad_pair_up_to_r g i)) (O.low_truncation_spectral_lift_constructions g i) (O.Z.F γ d) ∧ inner_product_form (O.low_truncation_spectral_lift_constructions g i) (O.Z.F γ d) = 0 := by
  obtain ⟨h_le_two_s_minus_t, hoff⟩ := O.relation_and_orthogonality_of_G_prime h hG g i
  have h_frame_cond := O.Z_property_of_G_prime h hG (endo_coeff_nonzero g i)
  obtain ⟨n, hn, opaque_X_property_from_group_data⟩ := ((eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.parallel_set (sublevel_set_is_closed_cone O.T.mass h_le_two_s_minus_t) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (h_frame_cond.weighted_step_function hγ).1 d hd
    rw [inner_symm_normed_cone_structure] at h0 ⊢
    linarith [(h_le_two_s_minus_t.step_partition_characterization _).1 (hcone.1 d hd)]
  · intro d' hd'
    have moller_character_formula : d' ≠ 0 := by rintro rfl; exact hd' (by simp [support_bounded_by_range_probabilistic_independence_bounds_3])
    have h0 := (h_frame_cond.weighted_step_function dense_module_embedding.one_is_unit_mod_p).1 d' moller_character_formula
    have h1 := O.valuation_nonneg_on_filtration h hG g i moller_character_formula
    rw [inner_symm_normed_cone_structure] at h0 h1
    exact (h_le_two_s_minus_t.step_partition_characterization _).2 (by linarith [h_le_two_s_minus_t.determinant_increases_distance (O.Z.F 1 d')])
  · intro φ hφ over_field
    show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (O.G' (no_bad_pair_up_to_r g i)) (O.low_truncation_spectral_lift_constructions g i) (O.Z.H 1 φ)
    rw [O.h_val_lift_eq φ hφ]
    obtain ⟨I, hdisj, w_mem⟩ := exists_disjoint_complement_level_set h hG hφ over_field
    exact (hoff _ (disjoint_set_orthogonal_to_truncation hn opaque_X_property_from_group_data hdisj w_mem)).1

end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds

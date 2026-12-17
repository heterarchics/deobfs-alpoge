module

public import Proofs.filtration_height_invariance
import Proofs.module_support_reindex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace scaled_grid_lattice
variable {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Γ : Type} [Group Γ] (a : group_action_on_matroid Γ M) (g : Γ)

theorem distance_invariant_under_action_scaled_grid_lattice (x y : M.F) : inner_product_form (a.to_module_map g x) (a.to_module_map g y) = inner_product_form x y := preserves_distance_matroid_filtration_valuation _ _ x y

theorem graph_of_action_is_subgroup : product_cone_class {x : M.F × M.F | a.to_module_map g x.1 = x.2} where
  zero := isometry_maps_zero_to_zero_matroid_filtration_valuation _ _
  smul := by
    rintro c x _ (rfl : a.to_module_map g x = _)
    exact isometry_preserves_smul_matroid_filtration_valuation _ _ c x
  box := by
    rintro x _ y _ (rfl : a.to_module_map g x = _) (rfl : a.to_module_map g y = _)
    exact isometry_preserves_addition_matroid_filtration_valuation _ _ x y
  closed := isClosed_eq ((linear_map_is_isometry (a.hom g) (a.log_cubed_bound g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((agg_commutes_with_hom p _ _ _ (a.hom g) (a.log_cubed_bound g Unit)).symm.trans (congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective v]
    exact hz v hv'

end scaled_grid_lattice

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j}

namespace valuation_lift_structure
variable (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ)
open scaled_grid_lattice
include h hG

theorem action_on_filtration_element (g : transfer_structure_congruence p j) {c : eventually_basis_fixing_subgroup p} (hc : ∀ a, c.1 (reduce_mod_p_probabilistic_independence_bounds_2 a) = reduce_mod_p_probabilistic_independence_bounds_2 (g.1 a)) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    O.T.b.to_module_map g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, choose_good_lift G (Submodule.span (ZMod p) {c.1 d}) n =
      (chosen_scalar_action_map W j).to_module_map g (choose_good_lift G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [eventually_stabilizing_equiv.stabilized_up_to_eventually g, span_singleton_eventually_le_filtration d] with n hn hB
    rw [module_action_eq_smul, smul_eq_probabilistic_independence_bounds h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.valuation_lift d hd, O.valuation_lift _ (by simpa using hd), O.T.h_module_map_compat g _ (measurable_or_integrable_span_one_projection h hG d), O.T.low_respects_eventual_equality (measurable_or_integrable_span_one_projection h hG _) e]

theorem action_fixes_filtration_H {g : transfer_structure_congruence p j} {i : ℕ} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g i) {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hi : vanishes_on_basis_below p i φ) :
    O.T.b.to_module_map g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := exists_disjoint_index_set h hG hφ hi
  rw [O.h_val_lift_eq φ hφ, O.T.action_commutes_with_limit, module_action_eq_smul, on _ _ (renaming_hom_respects_renaming even_embedding prime_pow_ge_two hg) hI.symm]

theorem distance_filtration_nonneg (g : transfer_structure_congruence p j) (i : ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) : 0 ≤ inner_product_form (O.low_on_finite_set g i) (O.Z.F 1 d) := by
  have hG' := up_nonzero_nonvanishing h hG (eval_coeff_nonzero g i)
  have norm_squared_bound := G_up_norm_squared h hG (eval_coeff_nonzero g i)
  have norm_sq_eq_eval : norm_from_origin (O.low_on_finite_set g i) ^ 2 = j * eval_option_pl_u η := by rw [(dist_zero_characterization (O.g_i_relation_holds h hG g i)).1, O.operator_preserves_norm, norm_squared_bound]
  have h_finite_place_log := O.height_squared_equals_log_p h hG hd
  have pos : 0 ≤ Real.log p + j * eval_option_pl_u η := by rw [← norm_sq_eq_eval, ← h_finite_place_log]; positivity
  have le : dist (O.low_on_finite_set g i) (O.Z.F 1 d) ≤ √(Real.log p + j * eval_option_pl_u η) := by
    rw [O.valuation_lift d hd]
    refine O.T.low_preserves_dist_bound (erased_index_family_has_property h hG g i) (measurable_or_integrable_span_one_projection h hG d) ?_
    filter_upwards [eventual_decomposition_of_G_n h hG g i, span_singleton_eventually_le_filtration d, eventually_stabilizing_equiv.stabilized_up_to_eventually g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := inner_product_self_eq_n_times_j_eta h hG n
    rw [inner_self_eq_norm_sq_normed_cone_structure_2, hV, norm_add_sq_x, norm_squared_bound, inner_prod_orthogonal_ball hG'.1 (membership_implies_support hG'.2) (support_membership_of_erased_sum h hG g i _)] at e₁
    have e₂ := pair_finsum_distrib (choose_good_lift G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (lift_to_zmod_p_pow (step_update g k))
    rw [Finset.sum_congr rfl fun k hk => single_vector_formula h hG hB (eval_coeff_nonzero g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), dist_symm_normed_cone_structure] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_formula_geodesic_square_embedding, squared_norm_span_one_eq_n_j_eta_plus_log_p h hG hd hB, mf_from_group_finset]
    rw [mf_from_group_finset] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [dist_sq_formula_geodesic_square_embedding, norm_sq_eq_eval, h_finite_place_log] at this
  linarith

include hγ
theorem action_step_commute (g : transfer_structure_congruence p j) {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) :
    O.T.b.to_module_map g (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_2 a)) = O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_2 (g.1 a)) := by
  obtain ⟨c, hc⟩ := admissible_sequence_has_limit g
  obtain ⟨i, hi⟩ := (eventually_stabilizing_equiv.stabilized_up_to_eventually g).exists
  rw [← hc]
  refine (O.Z.pull_extend_from_level_one_symmetric O.Z (graph_of_action_is_subgroup O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.action_on_filtration_element h hG g hc (not_divisible_implies_nonzero hd)
  · rw [functional_invariant_under_change_of_basis hi hc hφ']
    exact O.action_fixes_filtration_H h hG hi hφ hφ'

theorem distance_filtration_gamma_nonneg {i : ℕ} {u : W.M.F} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) even_embedding i) u)
    (hz : ∀ d, ¬ support_bounded_by_range_probabilistic_independence_bounds_2 p i d → ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) u ≤ inner_product_form (choose_good_lift G (Submodule.span (ZMod p) {d}) n) u)
    {d : finsupp_zmod_p p} (hd : d ≠ 0) : 0 ≤ inner_product_form (O.Z.F γ d) (O.full_step_window_sub u) := by
  rw [dist_symm_normed_cone_structure]
  refine (O.Z.span_set (sublevel_set_is_cone O.T.mass (O.full_step_window_sub u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.nonneg_height_of_limit h hG (not_divisible_implies_nonzero hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := exists_disjoint_index_set h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.h_val_lift_eq φ hφ, dist_symm_normed_cone_structure]
    exact (inner_prod_disjoint_supports hI.symm (functional_is_coefficient_and_supported h hG hφ).1 on hu).ge.trans (O.operator_distance_non_decreasing _ _)

theorem rank_by_counting_less {i : ℕ} {u : W.M.F} (hu : stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) even_embedding i)) u) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    0 ≤ inner_product_form (O.Z.F γ d) (O.full_step_window_sub u) := by
  refine O.distance_filtration_gamma_nonneg h hG hγ (hu.atom_in_empty_support (reindex_depends_on _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := coeff_surjective_scaled_grid_lattice (j := j) d
  obtain ⟨g, rfl, hg⟩ := exists_endo_with_prescribed_coeff_scaled_grid_lattice_2 hd
  exact (eventual_pairing_equality h hG (support_membership_from_agreement hg hu)).mono fun _ hn => hn.1.ge

theorem distance_filtration_gamma_nonneg_v3 {g : transfer_structure_congruence p j} {i : ℕ} {u : W.M.F} (hu : (mk_pair_via_embedding even_embedding g i).is_pull_family u)
    (hz : ∀ᶠ n in atTop, ∀ term_index_type ≤ bounded_functional_submodule p n, inner_product_form (choose_good_lift G term_index_type n) u = 0) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    0 ≤ inner_product_form (O.Z.F γ d) (O.full_step_window_sub u) := by
  obtain ⟨n, hn, hi⟩ := ((eventually_stabilizing_equiv.stabilized_up_to_eventually g).and (eventually_gt_atTop i)).exists
  refine O.distance_filtration_gamma_nonneg h hG hγ (support_in_range_set hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, span_singleton_eventually_le_filtration d] with m hm hB
  rw [← bot_eq_x h hG, hm _ hB, hm _ bot_le]

theorem orbit_filtration_orthogonality (g : transfer_structure_congruence p j) (i : ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (O.G' (step_update g i)) (O.low_on_finite_set g i) (O.Z.F γ d) ∧ inner_product_form (O.low_on_finite_set g i) (O.Z.F γ d) = 0 := by
  obtain ⟨H_dominates_image, off⟩ := O.g_i_relation_and_vanishing h hG g i
  obtain ⟨n, hn, hi⟩ := ((eventually_stabilizing_equiv.stabilized_up_to_eventually g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ inner_product_form (O.low_on_finite_set g i) (O.Z.F γ d) := by
    refine (O.Z.span_set (sublevel_set_is_cone O.T.mass (O.low_on_finite_set g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.distance_filtration_nonneg h hG g i (not_divisible_implies_nonzero hd)
    · obtain ⟨I, hI, on⟩ := exists_disjoint_index_set h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (support_membership_disjoint_finset hn hi hI on)
      rw [H_dominates_image.step_decomposition_iff, dist_symm_normed_cone_structure, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.h_val_lift_eq φ hφ, dist_symm_normed_cone_structure]
      exact k.ge
  have h₂ := ((O.nonzero_elem_has_nonzero_measure h hG (eval_coeff_nonzero g i)).invariant_extends_to_all_levels hγ).1 d hd
  have h₃ := H_dominates_image.mirror_inner_product_nonpos (O.Z.F γ d)
  rw [H_dominates_image.step_decomposition_iff]
  rw [dist_symm_normed_cone_structure] at h₁ h₂
  rw [dist_symm_normed_cone_structure (O.low_on_finite_set g i)]
  constructor <;> linarith
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds

module
public import Proofs.modular_taylor_expansion
import Proofs.measurable_independence
import Proofs.independent_pair_maps
import Proofs.finsum_modular_pair
import Proofs.convex_midpoint_identities
import Proofs.coloring_equivariance_stability

@[expose] public section
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear
open normed_smul_metric_space probabilistic_independence_bounds

section decomposition_data_entropy_decomposition_determinant
variable {Γ Δ : Type}

private theorem indep_of_finite_truncations {Z : product_finite_type → Γ} {artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : ℕ → product_finite_type → Δ} {g : ℕ → equiv_relabeling_as_monodromy_matrix} (h : moving_independent_sequence Z artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation l ω) Z := by
  induction N with
  | zero => exact (renaming_stabilizer_and_projections.indep_pair_left_component (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation (N + 1)) (computable_pair_computable_function_closure_5_2 (fun ω (l : Fin (N + 1)) => artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.shift_assoc ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] [Fintype Δ]

theorem projection_does_not_increase_norm {Z : product_finite_type → Γ} {e : product_finite_type → Δ} (he : uniform_random_variable e) (ind : Indep e Z) {Ξ x a b : W.M.F} (h_stabilizer_3 : stabilizer_of_fixed_point Z Ξ)
    (hx : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z e) x) (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_fixed_point e a) (hb : stabilizer_of_fixed_point Z b) (of_target : witt_congruence_pair Ξ x (a ⊞₂ b))
    (H_dominates_image : ∀ {Θ : Type} (V : product_finite_type → Θ), Indep V Z →
      ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace b ∧ ∀ y, stabilizer_of_fixed_point V y → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y) : norm_from_origin (proj_onto_config_range Z x) ≤ norm_from_origin b := by
  obtain ⟨artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation, g, rfl, h_equiv_exists⟩ := specialization_data_local_embedding_approximation.shift_equivalence_existence he ind
  have avg_convergence := (moving_independent_avg_convergence h_equiv_exists hx).2
  have h_avg_convergence := (moving_independent_avg_convergence h_equiv_exists (specialization_data_local_embedding_approximation.cond_set_closed_add (ha.mono (renaming_stabilizer_and_projections.relation_right_projection Z _)) (hb.mono (renaming_stabilizer_and_projections.relation_left_projection Z _)))).2
  rw [proj_add_independent_right ind (renaming_stabilizer_and_projections.measurable_self Z) hN ha hb, specialization_data_local_embedding_approximation.fixed_point_implies_projection_identity hb] at h_avg_convergence
  have d3 := sc_butterfly_convolution.martingale_limit_inequality (Ξ := Ξ) avg_convergence h_avg_convergence fun N => by
    obtain ⟨h_dense_subspace, dominates_image_bound, h_dominates, keep⟩ := H_dominates_image _ (indep_of_finite_truncations h_equiv_exists N)
    refine ⟨Ξ, h_dense_subspace, dominates_image_bound, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smul_add_2, hb _ (h_equiv_exists.keep i)]
      refine (modular_pair_constructions.filter_rel_image_nonempty dominates_image_bound).box _ (keep _ ?_) _ h_dominates
      exact (h_equiv_exists.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [witt_congruence_pair, ← h_stabilizer_3 _ (h_equiv_exists.keep i), sc_butterfly_convolution.invariant_under_group_action_multilinear_form_constructions]
      exact of_target
  exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end decomposition_data_entropy_decomposition_determinant

section Top
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))}

theorem indep_composed_with_L (hL : uniform_random_variable L) : Indep (zmod_digit_extraction p j ∘ L) (lift_to_residue_field p j ∘ L) :=
  (convex_finset_sum_and_digit_independence.digit_sums_independent_disjoint hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (convex_finset_sum_and_digit_independence.digit_sum_single_index_le_total (by simp))
    (convex_finset_sum_and_digit_independence.digit_agreement_implies_injective_on fun _ _ e => (convex_finset_sum_and_digit_independence.truncation_iff_digits_agree j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem property_of_composed (L : product_finite_type → ZMod (p ^ (j + 1))) : measurable_wrt L (computable_pair_computable_function_closure_5_2 (lift_to_residue_field p j ∘ L) (zmod_digit_extraction p j ∘ L)) :=
  fun _ _ e => convex_finset_sum_and_digit_independence.digit_determines_zmod_element fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (convex_finset_sum_and_digit_independence.truncation_iff_digits_agree j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem measurable_composed_function (hL : uniform_random_variable L) : stabilizer_of_fixed_point (lift_to_residue_field p j ∘ L) (taylor_expand_map W (j + 1) L) :=
  (config_range_nonempty_closed _).1.box_finset_sum fun i hi => (satisfies_probabilistic_independence_bounds_2 (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← cast_zmod_transitive le j.le_succ, ← cast_zmod_transitive le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem recursive_decomposition_D_shifted_sum_trilinear_2 (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hL : uniform_random_variable L) :
    digit_weighted_sum D (j + 1) γ L = D.dyadic_shell_filter (γ j) (zmod_digit_extraction p j ∘ L) ⊞₂ digit_weighted_sum D j γ (lift_to_residue_field p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (convex_finset_sum_and_digit_independence.multivariate_unit_transfer hL)
  rw [digit_weighted_sum, convex_finset_sum_and_digit_independence.range_sum_succ_decompose flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), add2_comm]
  refine congrArg _ (modular_pair_constructions.finsum_congr_probabilistic_independence_bounds fun i hi => congrArg _ (funext fun ω => ?_))
  exact (digit_invariant_under_lift (Finset.mem_range.1 hi) j.le_succ _).symm

theorem exists_good_approximant (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hL : uniform_random_variable L) {Θ : Type} (V : product_finite_type → Θ)
    (hV : Indep V (lift_to_residue_field p j ∘ L)) : ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (taylor_expand_map W (j + 1) L) h_dense_subspace ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (taylor_expand_map W (j + 1) L) h_dense_subspace (digit_weighted_sum D j γ (lift_to_residue_field p j ∘ L)) ∧ ∀ y, stabilizer_of_fixed_point V y → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (taylor_expand_map W (j + 1) L) h_dense_subspace y := by
  obtain ⟨e, he, ind⟩ := exists_independent_surjective (ZMod p) (hV.2.1.computable_pair_computable_function_closure_5_2 hV.1)
  obtain ⟨g, move, keep⟩ := renaming_stabilizer_and_projections.exists_equiv_of_measurable (convex_finset_sum_and_digit_independence.independence_coeff_preserved hL j.lt_succ_self) he (indep_composed_with_L hL) (renaming_stabilizer_and_projections.indep_pair_left_component ind)
  have hL' := hL.loc_rename g
  have low : lift_to_residue_field p j ∘ loc_rename g L = lift_to_residue_field p j ∘ L := keep
  have top : zmod_digit_extraction p j ∘ loc_rename g L = e := move
  have indep_reindexed : Indep (loc_rename g L) V := (ind.shift_assoc hV.symm).1.mono
    (fun _ _ e => property_of_composed (loc_rename g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.indep_exists_block indep_reindexed
  obtain ⟨H_dominates_image, -, -, step_bound_transfer, h_box_sum⟩ := base_and_box_sum_properties (D := D) hL' hB
  have T_r_determine_point : taylor_expand_map W (j + 1) (loc_rename g L) = taylor_expand_map W (j + 1) L := by
    rw [← base_is_equidistributed _ g L hL, measurable_composed_function hL g keep]
  rw [T_r_determine_point] at H_dominates_image step_bound_transfer h_box_sum
  refine ⟨_, H_dominates_image, ?_, fun y hy => h_box_sum y (hy.sqrt_2 off)⟩
  have up : digit_weighted_sum D j γ (lift_to_residue_field p j ∘ loc_rename g L) = _ := weighted_measure_up_compatibility j.le_succ hγ hL'
  rw [← low, up]
  refine step_bound_transfer _ fun i => ?_
  split_ifs
  exacts [hγ i, measurable_bdd_above_condition.const 0]

theorem measure_bound_recursive_step (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hL : uniform_random_variable L) {x : W.M.F} (hx : stabilizer_of_fixed_point L x)
    (of_target : witt_congruence_pair (taylor_expand_map W (j + 1) L) x (digit_weighted_sum D (j + 1) γ L)) :
    norm_from_origin (proj_onto_config_range (lift_to_residue_field p j ∘ L) x) ≤ norm_from_origin (digit_weighted_sum D j γ (lift_to_residue_field p j ∘ L)) := by
  have top := convex_finset_sum_and_digit_independence.independence_coeff_preserved hL j.lt_succ_self
  rw [recursive_decomposition_D_shifted_sum_trilinear_2 hγ hL] at of_target
  exact projection_does_not_increase_norm top (indep_composed_with_L hL) (measurable_composed_function hL) (hx.mono (property_of_composed L)) ((D.Z_equiv (hγ j)).phi_satisfies_property _ top)
    ((D.eqv _ (hγ j)).holds_operator_norm_indicator_properties top) ((weighted_measure_well_defined hγ).eqv.holds_operator_norm_indicator_properties (hL.comp (lift_map_is_injective j.le_succ))) of_target
    (exists_good_approximant hγ hL)
end Top

end entropy_decomposition_determinant.module_map_teichmuller.shifted_sum_trilinear

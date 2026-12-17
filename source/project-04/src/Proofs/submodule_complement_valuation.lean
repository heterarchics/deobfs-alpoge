module

public import Proofs.filtration_action_distance
import Proofs.module_support_reindex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}
variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

namespace scaled_grid_lattice
theorem complement_mem_iff {B : partition_block} {x : W.M.F} (hx : B.is_pull_family x) : normed_smul_metric_space.sieve_parameter_conditions (B.rel_neg_x W) (B.top W) x :=
  normed_smul_metric_space.sieve_parameter_conditions.symm ((B.H_dominates_image.step_decomposition_iff x).1 (partition_block.implies_top_relation hx))

omit [W.IsDense] in
theorem complement_sup_eq_zero (B : partition_block) : B.rel_neg_x W ⊞₂ B.top W = 0 := (add2_comm _ _).trans B.H_dominates_image

theorem complement_disjoint_sum {B : partition_block} {x x' : W.M.F} (hx : B.is_pull_family x) (hx' : B.is_pull_family x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.rel_neg_x W) ⊞₂ (x ⊞₂ B.rel_neg_x W) = B.rel_neg_x W := by
  have H_dominates_image := complement_sup_eq_zero (W := W) B
  rw [← sieve_parameter_conditions.shift_assoc H_dominates_image (sieve_parameter_conditions.box H_dominates_image (complement_mem_iff hx') (zero_mem_congruence_set H_dominates_image)) (complement_mem_iff hx), add2_comm _ x,
    ← sieve_parameter_conditions.shift_assoc H_dominates_image (complement_mem_iff hx) (complement_mem_iff hx'), e, B.H_dominates_image, midpoint_zero_left]

variable (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (g : transfer_structure_congruence p j) (i : ℕ)
include h hG

theorem complement_eventually : ∀ᶠ n in atTop, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels ((mk_pair_via_embedding even_embedding g i).top W) ((mk_pair_via_embedding even_embedding g i).rel_neg_x W) (mf_truncation G n) := by
  filter_upwards [eventual_decomposition_of_G_n h hG g i] with n hn
  have H_dominates_image := (mk_pair_via_embedding even_embedding g i).H_dominates_image (W := W)
  rw [hn, H_dominates_image.step_decomposition_iff]
  exact sieve_parameter_conditions.box H_dominates_image (complement_mem_iff (membership_implies_support (up_nonzero_nonvanishing h hG (eval_coeff_nonzero g i)).2)).symm
    ((H_dominates_image.step_decomposition_iff _).1 (partition_block.transform_vanishes_when_s_zero (support_membership_of_erased_sum h hG g i _)))

theorem eventually_val_shift_by_W : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) ((mk_pair_via_embedding even_embedding g i).rel_neg_x W) = -(j * eval_option_pl_u η) ∧
    ∀ x, (mk_pair_via_embedding even_embedding g i).is_pull_family x → inner_product_form (mf_truncation G n) (x ⊞₂ (mk_pair_via_embedding even_embedding g i).rel_neg_x W) = inner_product_form (mf_truncation G n) x - j * eval_option_pl_u η := by
  filter_upwards [complement_eventually h hG g i, eventually_inner_eq_j_eta_for_W_element h hG (eval_coeff_nonzero g i)] with n hn e
  have par := ((mk_pair_via_embedding even_embedding g i).H_dominates_image.step_decomposition_iff _).1 hn
  have e' : inner_product_form (mf_truncation G n) ((mk_pair_via_embedding even_embedding g i).rel_neg_x W) = -(j * eval_option_pl_u η) := by
    rw [(truncation_is_of g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [sieve_parameter_conditions.inner_add_le_right (complement_sup_eq_zero _) (complement_mem_iff hx) (normed_smul_metric_space.sieve_parameter_conditions.symm par), e', sub_eq_add_neg]⟩

theorem eventually_val_of_D_eta_l_j : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) = 0 :=
  (asymptotic_vanishing h hG g i).2.mono fun _ hn => by rw [← bot_eq_x h hG, (hn _ bot_le).1]

theorem top_W_decomposition : lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) = (mk_pair_via_embedding even_embedding g i).top W := by
  rw [(truncation_is_of g i).top, hG.lifted_G_plus_D_equals_W h (module_property_holds g i)]

theorem val_of_shifted_sum_equals_neg_j_eta : inner_product_form (G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).rel_neg_x W) =
    -(j * eval_option_pl_u η) := by
  have par := complement_mem_iff (membership_implies_support (up_nonzero_nonvanishing h hG (eval_coeff_nonzero g i)).2)
  rw [sieve_parameter_conditions.inner_add_le_right (complement_sup_eq_zero _) (complement_mem_iff (membership_implies_support (nonzero_nonvanishing_scaled_grid_lattice_3 h hG (eval_coeff_nonzero g i)).2)) par, dist_symm_normed_cone_structure,
    (hG.lifted_G_and_up_inner_products h (module_property_holds g i)).2.1]
  rw [normed_smul_metric_space.sieve_parameter_conditions, (truncation_is_of g i).top, dist_symm_normed_cone_structure _ (kernel_quotient_path_construction W _),
    (hG.G_up_n_properties h j.le_succ).2.2.2.2.1 _ (module_property_holds g i)] at par
  linarith
end scaled_grid_lattice

namespace valuation_lift_structure
variable (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ)
open scaled_grid_lattice
include h hG

theorem map_top_is_top (g : transfer_structure_congruence p j) (i : ℕ) : O.A_is_normal ((mk_pair_via_embedding even_embedding g i).top W) =
    (O.G' (derivation_wronskian_property_transfer g i) ⊞₂ O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g i))) ⊞₂ O.A_is_normal (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) := by
  have ha := eval_coeff_nonzero g i
  rw [← O.decomposition_of_mapped_elem h hG ha, ← top_W_decomposition h hG]
  refine (O.T.additive_norm_implies_isometry ?_).2
  filter_upwards [eventually_inner_eq_j_eta_for_W_element h hG ha, eventually_inner_eq_j_eta_for_special_element h hG ha, eventually_val_of_D_eta_l_j h hG g i] with n e₁ e₂ e₃
  rw [top_W_decomposition h hG, (truncation_is_of g i).top, e₁, e₂, e₃, add_zero]

theorem quotient_map_W (g : transfer_structure_congruence p j) (i : ℕ) : O.A_is_normal ((mk_pair_via_embedding even_embedding g i).rel_neg_x W) =
    O.A_is_normal (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).rel_neg_x W) ⊞₂ O.A_is_normal (lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).rel_neg_x W) := by
  have ha := eval_coeff_nonzero g i
  have hf := membership_implies_support (nonzero_nonvanishing_scaled_grid_lattice_2 h hG ha).2
  have hC := membership_implies_support (nonzero_nonvanishing_scaled_grid_lattice_3 h hG ha).2
  have e := complement_disjoint_sum hf hC (top_W_decomposition h hG g i)
  refine (congrArg _ e.symm).trans (O.T.additive_norm_implies_isometry ?_).2
  filter_upwards [eventually_val_shift_by_W h hG g i, eventually_inner_eq_j_eta_for_special_element h hG ha, eventually_val_of_D_eta_l_j h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem quotient_map_trivial_element (i : ℕ) : O.A_is_normal (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).rel_neg_x W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.low_on_finite_set 1 i := by
  have ha := eval_coeff_nonzero (1 : transfer_structure_congruence p j) i
  have hf := nonzero_nonvanishing_scaled_grid_lattice_2 h hG ha
  have hC := nonzero_nonvanishing_scaled_grid_lattice_3 h hG ha
  obtain ⟨-, hN, hon, -⟩ := swap_sum_components ⟨hf.1, membership_implies_support hf.2⟩ ⟨hC.1, membership_implies_support hC.2⟩ (top_W_decomposition h hG 1 i)
  have gb_result := val_of_shifted_sum_equals_neg_j_eta h hG 1 i
  have eval_at_point_derivation_wronskian_galois_invariance : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).rel_neg_x W) =
      -(j * eval_option_pl_u η) := by
    filter_upwards [eventually_val_shift_by_W h hG 1 i, eventually_val_of_D_eta_l_j h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (membership_implies_support hC.2), e₂, zero_sub]
  have d_n_times_sum_squared_plus_one : eventually_vanishing_lift D η l G (Finsupp.lapply i) =
      G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 i)) ⊞₂ (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).rel_neg_x W) := lapply_functional_decomposition h hG i
  generalize computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).rel_neg_x W = v at *
  obtain ⟨iso, add⟩ := O.T.additive_norm_implies_isometry (u := G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 i))) (u' := v) (by
    filter_upwards [eventually_vanishes_at_infinity h hG (finsupp_lapply_property i), eventually_inner_eq_j_eta_for_up_element h hG ha, eval_at_point_derivation_wronskian_galois_invariance] with n e₁ e₂ e₃
    rw [← d_n_times_sum_squared_plus_one, e₁, e₂, e₃, add_neg_cancel])
  have H_dominates_image := O.g_i_relation_holds h hG 1 i
  have h₁ : inner_product_form (O.A_is_normal v) (O.G' (derivation_wronskian_property_transfer 1 i)) = -(j * eval_option_pl_u η) := by
    rw [dist_symm_normed_cone_structure, inner_product_form, O.operator_preserves_norm, O.operator_preserves_norm, iso]
    exact gb_result
  have h₂ : j * eval_option_pl_u η ≤ inner_product_form (O.A_is_normal v) (O.low_on_finite_set 1 i) := O.lower_bound_via_limit h hG 1 i (eval_at_point_derivation_wronskian_galois_invariance.mono fun n hn => by
    rw [hn, dist_symm_normed_cone_structure, inner_prod_orthogonal_ball hN hon (support_membership_of_erased_sum h hG 1 i _), zero_sub, neg_neg])
  have par : normed_smul_metric_space.sieve_parameter_conditions (O.G' (derivation_wronskian_property_transfer 1 i)) (O.low_on_finite_set 1 i) (O.A_is_normal v) := le_antisymm (H_dominates_image.mirror_inner_product_nonpos _) (by linarith)
  rw [O.h_val_lift_eq _ (finsupp_lapply_property i), d_n_times_sum_squared_plus_one, add, add2_comm _ (O.T.A_is_normal.to_module_map v)]
  exact (sieve_parameter_conditions.relation_descend H_dominates_image par).symm

include hγ
theorem sub_unit_has_trivial_valuation (i i' : ℕ) :
    inner_product_form (O.A_is_normal ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    inner_product_form (O.A_is_normal ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).rel_neg_x W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := eval_coeff_nonzero (1 : transfer_structure_congruence p j) i
  have hd : (Finsupp.single i' 1 : finsupp_zmod_p p) ≠ 0 := by simp
  have one : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
  have greedy_orthogonal_outside := (asymptotic_vanishing h hG 1 i).2
  have lift_upper_half_plane : inner_product_form (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [eval_one_eq_basis, single_image]
    split_ifs with e
    · simp [e, O.Z.f_f_invariant_under_relation hγ one hd]
    · exact O.Z.pairing_f_f_orthogonal hγ one (single_linear_independent (Ne.symm e))
  have d_n_times_sum_squared_plus_one : inner_product_form (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.f_h_cross_invariant hγ one (finsupp_lapply_property i) (by simp [e])]
      simp
    · rw [O.Z.pairing_f_h_zero_when_phi_vanishes hγ one (finsupp_lapply_property i) hd (by simp [e]), neg_zero]
  have gb_result := ((O.nonzero_elem_has_nonzero_measure h hG ha).invariant_extends_to_all_levels hγ).1 _ hd
  have h_orth := (O.orbit_filtration_orthogonality h hG hγ 1 i hd).2
  have weierstrass_rhs_toK := O.distance_filtration_gamma_nonneg_v3 h hG hγ (membership_implies_support (nonzero_nonvanishing_scaled_grid_lattice_3 h hG ha).2) (greedy_orthogonal_outside.mono fun _ hn term_index_type hB => (hn term_index_type hB).1) hd
  have pf := O.distance_filtration_gamma_nonneg_v3 h hG hγ ((ball_nonempty_closed _).1.box _ (membership_implies_support (nonzero_nonvanishing_scaled_grid_lattice_2 h hG ha).2) _ (partition_block.top_and _).2)
    (greedy_orthogonal_outside.mono fun _ hn term_index_type hB => (hn term_index_type hB).2) hd
  have le := (O.T.constant_preserves_relation (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).H_dominates_image (complement_eventually h hG 1 i)).1.mirror_inner_product_nonpos (O.Z.F γ (Finsupp.single i' 1))
  have top := O.map_top_is_top h hG 1 i
  have neg := O.quotient_map_W h hG 1 i
  rw [O.quotient_map_trivial_element h hG] at neg
  rw [dist_symm_normed_cone_structure] at gb_result h_orth
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := inner_add_le_right z (O.G' (derivation_wronskian_property_transfer 1 i)) (O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) i)))
  have t₂ := (inner_add_le_right z _ _).trans_eq (congrArg (inner_product_form z) top.symm)
  have n₁ := inner_add_le_right z (O.Z.H 1 (Finsupp.lapply i)) (O.low_on_finite_set 1 i)
  have n₂ := (inner_add_le_right z _ _).trans_eq (congrArg (inner_product_form z) neg.symm)
  rw [dist_symm_normed_cone_structure _ z, dist_symm_normed_cone_structure _ z]
  constructor <;> linarith

theorem top_val (g : transfer_structure_congruence p j) (i i' : ℕ) :
    inner_product_form (O.A_is_normal ((mk_pair_via_embedding even_embedding g i).top W)) (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    inner_product_form (O.A_is_normal ((mk_pair_via_embedding even_embedding g i).rel_neg_x W)) (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have component_eval_map : mk_pair_via_embedding even_embedding g i = (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).move (sq_2 _ even_embedding g) := by simp [mk_pair_via_embedding, partition_block.move]
  obtain ⟨top, neg⟩ := partition_block.move_top_smul (W := W) (sq_2 _ even_embedding g) (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i)
  have act := O.action_step_commute h hG hγ g (eval_coeff_nonzero 1 i')
  rw [eval_one_eq_basis, single_image] at act
  rw [component_eval_map, top, neg, ← module_action_eq_smul, ← module_action_eq_smul, A_is_normal, A_is_normal, ← O.T.action_commutes_with_limit, ← O.T.action_commutes_with_limit, ← act, distance_invariant_under_action_scaled_grid_lattice, distance_invariant_under_action_scaled_grid_lattice]
  exact O.sub_unit_has_trivial_valuation h hG hγ i i'
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds

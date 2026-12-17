module

public import Proofs.transfer_filtration

import Proofs.scaled_grid_lattice

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j}

namespace scaled_grid_lattice

theorem complement_in_top {B : partition_block} {x : W.M.F} (hx : B.is_pull_family x) : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.tag_negate W) (B.top W) x := by
  exact ((partition_block.top_relation B).witness_equivalence_under_condition.mp (partition_block.predicate_implies_measure_equality hx)).symm

omit [W.IsDense] in
theorem lift_sum_eq_zero (B : partition_block) : B.tag_negate W ⊞₂ B.top W = 0 := by
  exact (partition_block.top_relation (W := W) B).symm

theorem complement_join_identity {B : partition_block} {x x' : W.M.F} (hx : B.is_pull_family x) (hx' : B.is_pull_family x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.tag_negate W) ⊞₂ (x ⊞₂ B.tag_negate W) = B.tag_negate W := by
  have h0 := lift_sum_eq_zero (W := W) B
  have ha := valid_params_probabilistic_independence_bounds.box h0 (complement_in_top hx') (complement_in_top (partition_block.top_tree_pullback_submodule B).2)
  rw [← valid_params_probabilistic_independence_bounds.associativity_x h0 ha (complement_in_top hx), op_commutativity (x' ⊞₂ B.tag_negate W) x,
    ← valid_params_probabilistic_independence_bounds.associativity_x h0 (complement_in_top hx) (complement_in_top hx'), e, op_commutativity (B.top W), h0, midpoint_zero_left]

variable (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (g : transfer_structure_congruence p j) (i : ℕ)

include h hG

theorem v_vprime_bilinear_at_h0 :
    ∀ᶠ n in atTop, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((mk_pair_via_embedding even_embedding g i).top W) ((mk_pair_via_embedding even_embedding g i).tag_negate W) (mf_truncation G n) := by
  filter_upwards [eventually_decomposition_erase h hG g i] with n hn
  have o := partition_block.top_relation (W := W) (mk_pair_via_embedding even_embedding g i)
  rw [hn, o.witness_equivalence_under_condition]
  exact valid_params_probabilistic_independence_bounds.box o (o.witness_equivalence_under_condition.mp (partition_block.predicate_implies_measure_equality (membership_implies_property_scaled_grid_lattice (up_embedded_null_and_separated h hG (endo_coeff_nonzero g i)).2)))
    (o.witness_equivalence_under_condition.mp (partition_block.separation_under_open_subset (filter_membership_erase_index h hG g i _)))

theorem eventually_valuation_shift : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) ((mk_pair_via_embedding even_embedding g i).tag_negate W) = -(j * log_ratio_expr η) ∧
    ∀ x, (mk_pair_via_embedding even_embedding g i).is_pull_family x →
      inner_product_form (mf_truncation G n) (x ⊞₂ (mk_pair_via_embedding even_embedding g i).tag_negate W) = inner_product_form (mf_truncation G n) x - j * log_ratio_expr η := by
  filter_upwards [v_vprime_bilinear_at_h0 h hG g i, eventually_value h hG (endo_coeff_nonzero g i)] with n hk hF
  have hp : normed_smul_metric_space.valid_params_probabilistic_independence_bounds ((mk_pair_via_embedding even_embedding g i).tag_negate W) ((mk_pair_via_embedding even_embedding g i).top W) (mf_truncation G n) :=
    ((partition_block.top_relation _).witness_equivalence_under_condition.mp hk).symm
  have hn : inner_product_form (mf_truncation G n) ((mk_pair_via_embedding even_embedding g i).tag_negate W) = -(j * log_ratio_expr η) := by
    have := hp; rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, (is_property_of_construction g i).top] at this; linarith
  exact ⟨hn, fun x hx => by rw [valid_params_probabilistic_independence_bounds.additive_pairing (lift_sum_eq_zero _) (complement_in_top hx) hp, hn]; ring⟩

theorem eventually_valuation_vanishes : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i))) = 0 :=
  (digit_element_vanishing h hG g i).2.mono fun n hn => by rw [← bottom_equals h hG]; exact (hn ⊥ bot_le).1

theorem join_decomposition_top : lift_one_plus G (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i)) ⊞₂ computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i)) = (mk_pair_via_embedding even_embedding g i).top W := by
  rw [(is_property_of_construction g i).top]; exact good_function_structure_probabilistic_independence_bounds.transform_G_decomposition h hG (single_coordinate_is_good g i)

theorem valuation_shifted_complement :
    inner_product_form (G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i))) (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).tag_negate W) =
      -(j * log_ratio_expr η) := by
  have hu := single_coordinate_is_good (p := p) g i
  have hp := complement_in_top (membership_implies_property_scaled_grid_lattice (up_embedded_null_and_separated h hG (endo_coeff_nonzero g i)).2)
  rw [valid_params_probabilistic_independence_bounds.additive_pairing (lift_sum_eq_zero _) (complement_in_top (membership_implies_property_scaled_grid_lattice (D_eta_l_embedded_null_and_separated h hG (endo_coeff_nonzero g i)).2)) hp, inner_symm_normed_cone_structure,
    (good_function_structure_probabilistic_independence_bounds.gauss_sum_mixed_properties h hG hu).2.1]
  have hm := (good_function_structure_probabilistic_independence_bounds.G_up_properties h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, (is_property_of_construction g i).top, inner_symm_normed_cone_structure _ (kernel_quotient_path_construction W _)] at hp
  linarith

end scaled_grid_lattice

namespace valuation_lift_structure

variable (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : measurable_bdd_above_on_Ico p γ)

open scaled_grid_lattice

include h hG

theorem map_top_is_top (g : transfer_structure_congruence p j) (i : ℕ) : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).top W) =
    (O.G' (no_bad_pair_up_to_r g i) ⊞₂ O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g i))) ⊞₂ O.to_onnf_abbrev (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i))) := by
  have hd := endo_coeff_nonzero g i
  rw [← join_decomposition_top h hG g i, ← norm_eq_add_of_nonzero O h hG hd]
  refine (O.T.additive_inner_product_preserves_metric_and_group ?_).2
  filter_upwards [eventually_value h hG hd, eventually_direct_sum_value h hG hd, eventually_valuation_vanishes h hG g i] with n a b c
  rw [join_decomposition_top h hG g i, (is_property_of_construction g i).top, a, b, c]; ring

theorem quotient_complement_decomposition (g : transfer_structure_congruence p j) (i : ℕ) : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).tag_negate W) =
    O.to_onnf_abbrev (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).tag_negate W) ⊞₂
      O.to_onnf_abbrev (lift_one_plus G (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).tag_negate W) := by
  have hd := endo_coeff_nonzero g i
  have hf := membership_implies_property_scaled_grid_lattice (G_embedded_null_and_separated h hG hd).2
  have hC := membership_implies_property_scaled_grid_lattice (D_eta_l_embedded_null_and_separated h hG hd).2
  have e := complement_join_identity hf hC (join_decomposition_top h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.additive_inner_product_preserves_metric_and_group ?_).2
  filter_upwards [eventually_valuation_shift h hG g i, eventually_direct_sum_value h hG hd, eventually_valuation_vanishes h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring

theorem quotient_complement_identity_element (i : ℕ) : O.to_onnf_abbrev (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.low_truncation_spectral_lift_constructions 1 i := by
  have hd := endo_coeff_nonzero (1 : transfer_structure_congruence p j) i
  have hC := membership_implies_property_scaled_grid_lattice (D_eta_l_embedded_null_and_separated h hG hd).2
  have top_relation := O.relation_G_prime_and h hG 1 i
  have hy := lapply_decomposition h hG (D := D) (η := η) (l := l) i
  have add : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) (G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)) ⊞₂
      (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W)) =
      inner_product_form (mf_truncation G n) (G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i))) +
        inner_product_form (mf_truncation G n) (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W) := by
    filter_upwards [eventually_zero_at_top h hG (lapply_is_additive i), eventually_up_value h hG hd, eventually_valuation_shift h hG 1 i,
      eventually_valuation_vanishes h hG 1 i] with n a b c e
    rw [identity_coeff_at_index, ← hy, a, ← identity_coeff_at_index, b, c.2 _ hC, e]; ring
  have k : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (O.G' (no_bad_pair_up_to_r 1 i)) (O.low_truncation_spectral_lift_constructions 1 i)
      (O.to_onnf_abbrev (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W)) := by
    have off := filter_membership_erase_index h hG 1 i
    have h₁ := O.bilinear_form_monotone_under_O (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W)
      (G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)))
    rw [inner_symm_normed_cone_structure, valuation_shifted_complement h hG] at h₁
    have h₂ := O.lower_bound_via_eventual_dominance h hG 1 i (r := j * log_ratio_expr η)
        (u := computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W) <| by
      filter_upwards [eventually_valuation_shift h hG 1 i, eventually_valuation_vanishes h hG 1 i] with n a c
      have option_elim_selector := (partition_block.top_relation (W := W) (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i)).witness_equivalence_under_condition.mp
        (partition_block.separation_under_open_subset (off (Finset.range n)))
      rw [valid_params_probabilistic_independence_bounds.additive_pairing (lift_sum_eq_zero _) (complement_in_top hC) option_elim_selector.symm, a.2 _ hC, c,
        inner_symm_normed_cone_structure, inner_orthogonal_complement_zero (D_eta_l_embedded_null_and_separated h hG hd).1 hC (off _), inner_symm_normed_cone_structure,
        inner_orthogonal_complement_zero (partition_block.apply_satisfies (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i)).2 (partition_block.top_tree_pullback_submodule _).2 (off _)]
      linarith
    rw [top_relation.step_partition_characterization]
    linarith [top_relation.determinant_increases_distance (O.to_onnf_abbrev (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W))]
  rw [O.h_val_lift_eq _ (lapply_is_additive i), hy, ← identity_coeff_at_index, (O.T.additive_inner_product_preserves_metric_and_group add).2, op_commutativity (O.to_onnf_abbrev _),
    top_relation.between_add_n_identity k]

include hγ

theorem sub_unit_trivial (i i' : ℕ) :
    inner_product_form (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    inner_product_form (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (Finsupp.single i' 1 : finsupp_zmod_p p) ≠ 0 := by simp
  have e₁ : reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r (1 : transfer_structure_congruence p j) i) = Finsupp.single i 1 := by rw [identity_coeff_at_index, coeff_of_single]
  have hd := endo_coeff_nonzero (1 : transfer_structure_congruence p j) i
  have hC := membership_implies_property_scaled_grid_lattice (D_eta_l_embedded_null_and_separated h hG hd).2
  have bilinear_form_neg_left := (bounded_fixed_set_nonempty_closed (mk_pair_via_embedding even_embedding 1 i)).1.box _ (membership_implies_property_scaled_grid_lattice (G_embedded_null_and_separated h hG hd).2) _ (partition_block.top_tree_pullback_submodule _).2
  have ideal_restriction := O.valuation_zero_on_filtration h hG hγ 1 i hd'
  have quaternion_complex_linear_matrix := ((O.relation_G_prime_and h hG 1 i).step_partition_characterization _).1 ideal_restriction.1
  have char_zero_extension := (digit_element_vanishing h hG 1 i).2
  have weierstrass_rhs_toK := O.valuation_nonneg_vanishing_condition h hG hγ hC (char_zero_extension.mono fun n hn term_index_type hB => (hn term_index_type hB).1) hd'
  have pf := O.valuation_nonneg_vanishing_condition h hG hγ bilinear_form_neg_left (char_zero_extension.mono fun n hn term_index_type hB => (hn term_index_type hB).2) hd'
  have commutation_relation_with_lifting : inner_product_form (O.Z.F 1 (Finsupp.single i 1)) (O.Z.F γ (Finsupp.single i' 1)) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with hi
    · subst hi; rw [O.Z.f_f_inner_product (γ := 1) (γ' := γ) (measurable_bdd_above_on_Ico.const 1) hγ hd']; simp
    · exact O.Z.f_f_indep_zero (γ := 1) (γ' := γ) (measurable_bdd_above_on_Ico.const 1) hγ (single_independent hi)
  have smooth_function_bound_prop : inner_product_form (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.f_h_inner_product (γ := γ) (γ' := 1) hγ (measurable_bdd_above_on_Ico.const 1) (lapply_is_additive i) (by simp)]; simp
    · rw [O.Z.f_h_vanishing_zero (γ := γ) (γ' := 1) hγ (measurable_bdd_above_on_Ico.const 1) (lapply_is_additive i) hd'
        (by simp [hi]), neg_zero]
  have top_relation : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).top W) ⊞₂ O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W) =
      0 := by
    rw [← (O.T.additive_inner_product_preserves_metric_and_group ?_).2, partition_block.top_relation]
    · exact finite_strict_complete_distance.chain_transfer_class.determinant_zero _
    filter_upwards [eventually_valuation_shift h hG 1 i, eventually_value h hG hd] with n a b
    rw [partition_block.top_relation, inner_zero_right_normed_cone_structure_3, (is_property_of_construction 1 i).top, b, a.1]; ring
  have s := antipodal_inner_product_nonpos top_relation (O.Z.F γ (Finsupp.single i' 1))
  have t₁ := additive_pairing (O.Z.F γ (Finsupp.single i' 1))
    (O.G' (no_bad_pair_up_to_r 1 i) ⊞₂ O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r (1 : transfer_structure_congruence p j) i))) (O.to_onnf_abbrev (computable_function_closure_3 D η l j (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i))))
  have t₂ := additive_pairing (O.Z.F γ (Finsupp.single i' 1)) (O.G' (no_bad_pair_up_to_r 1 i))
    (O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r (1 : transfer_structure_congruence p j) i)))
  have n₁ := additive_pairing (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.low_truncation_spectral_lift_constructions 1 i)
    (O.to_onnf_abbrev (lift_one_plus G (lift_to_zmod_p_pow (no_bad_pair_up_to_r (1 : transfer_structure_congruence p j) i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W))
  have n₂ := additive_pairing (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) (O.low_truncation_spectral_lift_constructions 1 i)
  rw [← map_top_is_top O h hG, e₁] at t₁
  rw [e₁, inner_symm_normed_cone_structure (O.Z.F γ _) (O.Z.F 1 _), commutation_relation_with_lifting] at t₂
  rw [← quotient_complement_identity_element O h hG, ← quotient_complement_decomposition O h hG] at n₁
  rw [smooth_function_bound_prop, ← quotient_complement_identity_element O h hG] at n₂
  rw [inner_symm_normed_cone_structure] at ideal_restriction
  rw [inner_symm_normed_cone_structure (O.to_onnf_abbrev _), inner_symm_normed_cone_structure (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W))]
  constructor <;> linarith [ideal_restriction.2]

theorem top_val (g : transfer_structure_congruence p j) (i i' : ℕ) :
    inner_product_form (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).top W)) (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    inner_product_form (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).tag_negate W)) (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have alg_hom_result : mk_pair_via_embedding even_embedding g i = (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).move (density_x _ even_embedding g) := by
    simp only [mk_pair_via_embedding, partition_block.move, map_one, mul_one]
  have hd' : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds i' : finsupp_zmod_p_pow p j) ≠ 0 := by rw [coeff_of_single]; simp
  have lift_upper_half_plane : O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g i')) = O.T.b.to_module_map g (O.Z.F γ (Finsupp.single i' 1)) := by
    rw [← coeff_of_single, O.morphism_act_step_compat h hG hγ g hd']
  have cylinder_indicator : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).top W) = O.T.b.to_module_map g (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).top W)) := by
    rw [O.T.group_action_commutes_with_limit, scalar_action_homomorphism_evaluation, alg_hom_result, (partition_block.move_top_equivariance _ _).1]
  have en : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).tag_negate W) = O.T.b.to_module_map g (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).tag_negate W)) := by
    rw [O.T.group_action_commutes_with_limit, scalar_action_homomorphism_evaluation, alg_hom_result, (partition_block.move_top_equivariance _ _).2]
  rw [lift_upper_half_plane, cylinder_indicator, en, action_pairing_symmetry, action_pairing_symmetry]; exact O.sub_unit_trivial h hG hγ i i'

end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds

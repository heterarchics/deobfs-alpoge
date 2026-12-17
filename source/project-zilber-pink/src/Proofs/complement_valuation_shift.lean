module

public import Proofs.transfer_filtration_valuation

import Proofs.scaled_grid_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (move move_top_equivariance)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

namespace scaled_grid_lattice

theorem complement_in_top {B : partition_block} {x : W.M.F} (hx : B.is_pull_family x) : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.neg_2 W) (B.top W) x := by
  exact ((partition_block.weight_inverse_exists B).witness_equivalence_under_condition.mp (partition_block.predicate_implies_measure_equality hx)).symm

omit [W.IsDense] in
theorem lift_sum_eq_zero (B : partition_block) : B.neg_2 W ⊞₂ B.top W = 0 := by
  exact (partition_block.weight_inverse_exists (W := W) B).symm

theorem complement_join_identity {B : partition_block} {x x' : W.M.F} (hx : B.is_pull_family x) (hx' : B.is_pull_family x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.neg_2 W) ⊞₂ (x ⊞₂ B.neg_2 W) = B.neg_2 W := by
  have h0 := lift_sum_eq_zero (W := W) B
  have ha := valid_params_probabilistic_independence_bounds.box h0 (complement_in_top hx') (complement_in_top (partition_block.top_tree_pullback_submodule B).2)
  rw [← valid_params_probabilistic_independence_bounds.shift_associativity h0 ha (complement_in_top hx), op_commutativity (x' ⊞₂ B.neg_2 W) x,
    ← valid_params_probabilistic_independence_bounds.shift_associativity h0 (complement_in_top hx) (complement_in_top hx'), e, op_commutativity (B.top W), h0, midpoint_zero_left]

variable (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (g : transfer_structure_congruence p j) (i : ℕ)

include h hG

theorem eventually_valuation_on_complement :
    ∀ᶠ n in atTop, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((mk_pair_via_embedding even_embedding g i).top W) ((mk_pair_via_embedding even_embedding g i).neg_2 W) (mf_truncation G n) := by
  filter_upwards [eventually_decomposition_erase h hG g i] with n hn
  have o := partition_block.weight_inverse_exists (W := W) (mk_pair_via_embedding even_embedding g i)
  rw [hn, o.witness_equivalence_under_condition]
  exact valid_params_probabilistic_independence_bounds.box o (o.witness_equivalence_under_condition.mp (partition_block.predicate_implies_measure_equality (membership_implies_property_scaled_grid_lattice (up_embedded_null_and_separated h hG (endo_coeff_nonzero g i)).2)))
    (o.witness_equivalence_under_condition.mp (partition_block.implies_block_move_decomposition (filter_membership_erase_index h hG g i _)))

theorem eventually_valuation_shift : ∀ᶠ n in atTop, fin_sum_inclusion (mf_truncation G n) ((mk_pair_via_embedding even_embedding g i).neg_2 W) = -(j * log_ratio_expr η) ∧
    ∀ x, (mk_pair_via_embedding even_embedding g i).is_pull_family x →
      fin_sum_inclusion (mf_truncation G n) (x ⊞₂ (mk_pair_via_embedding even_embedding g i).neg_2 W) = fin_sum_inclusion (mf_truncation G n) x - j * log_ratio_expr η := by
  filter_upwards [eventually_valuation_on_complement h hG g i, eventually_value h hG (endo_coeff_nonzero g i)] with n hk hF
  have hp : normed_smul_metric_space.valid_params_probabilistic_independence_bounds ((mk_pair_via_embedding even_embedding g i).neg_2 W) ((mk_pair_via_embedding even_embedding g i).top W) (mf_truncation G n) :=
    ((partition_block.weight_inverse_exists _).witness_equivalence_under_condition.mp hk).symm
  have hn : fin_sum_inclusion (mf_truncation G n) ((mk_pair_via_embedding even_embedding g i).neg_2 W) = -(j * log_ratio_expr η) := by
    have := hp; rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, (is_property_of_construction g i).top] at this; linarith
  exact ⟨hn, fun x hx => by rw [valid_params_probabilistic_independence_bounds.additive_pairing (lift_sum_eq_zero _) (complement_in_top hx) hp, hn]; ring⟩

theorem eventually_valuation_vanishes : ∀ᶠ n in atTop, fin_sum_inclusion (mf_truncation G n) (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i))) = 0 :=
  (digit_element_vanishing h hG g i).2.mono fun n hn => by rw [← bottom_equals h hG]; exact (hn ⊥ bot_le).1

theorem join_decomposition_top : lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i)) = (mk_pair_via_embedding even_embedding g i).top W := by
  rw [(is_property_of_construction g i).top]; exact good_function_structure_probabilistic_independence_bounds.transform_G_decomposition h hG (single_coordinate_is_good g i)

theorem valuation_shifted_complement :
    fin_sum_inclusion (G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).neg_2 W) =
      -(j * log_ratio_expr η) := by
  have hu := single_coordinate_is_good (p := p) g i
  have hp := complement_in_top (membership_implies_property_scaled_grid_lattice (up_embedded_null_and_separated h hG (endo_coeff_nonzero g i)).2)
  rw [valid_params_probabilistic_independence_bounds.additive_pairing (lift_sum_eq_zero _) (complement_in_top (membership_implies_property_scaled_grid_lattice (D_eta_l_embedded_null_and_separated h hG (endo_coeff_nonzero g i)).2)) hp, hermitian_trace_form_symmetric,
    (good_function_structure_probabilistic_independence_bounds.gauss_sum_mixed_properties h hG hu).2.1]
  have hm := (good_function_structure_probabilistic_independence_bounds.G_up_properties h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, (is_property_of_construction g i).top, hermitian_trace_form_symmetric _ (gamma_condition W _)] at hp
  linarith

end scaled_grid_lattice

namespace valuation_lift_structure

variable (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : measurable_bdd_above_on_Ico p γ)

open scaled_grid_lattice

include h hG

theorem quotient_top_decomposition (g : transfer_structure_congruence p j) (i : ℕ) : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).top W) =
    (O.G' (apply_group_element_at_index g i) ⊞₂ O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g i))) ⊞₂ O.to_onnf_abbrev (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i))) := by
  have hd := endo_coeff_nonzero g i
  rw [← join_decomposition_top h hG g i, ← norm_eq_add_of_nonzero O h hG hd]
  refine (O.T.additive_inner_product_preserves_metric_and_group ?_).2
  filter_upwards [eventually_value h hG hd, eventually_direct_sum_value h hG hd, eventually_valuation_vanishes h hG g i] with n a b c
  rw [join_decomposition_top h hG g i, (is_property_of_construction g i).top, a, b, c]; ring

theorem quotient_complement_decomposition (g : transfer_structure_congruence p j) (i : ℕ) : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).neg_2 W) =
    O.to_onnf_abbrev (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).neg_2 W) ⊞₂
      O.to_onnf_abbrev (lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i)) ⊞₂ (mk_pair_via_embedding even_embedding g i).neg_2 W) := by
  have hd := endo_coeff_nonzero g i
  have hf := membership_implies_property_scaled_grid_lattice (G_embedded_null_and_separated h hG hd).2
  have hC := membership_implies_property_scaled_grid_lattice (D_eta_l_embedded_null_and_separated h hG hd).2
  have e := complement_join_identity hf hC (join_decomposition_top h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.additive_inner_product_preserves_metric_and_group ?_).2
  filter_upwards [eventually_valuation_shift h hG g i, eventually_direct_sum_value h hG hd, eventually_valuation_vanishes h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring

theorem quotient_complement_identity_element (i : ℕ) : O.to_onnf_abbrev (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.low_truncation_spectral_lift_constructions 1 i := by
  have hd := endo_coeff_nonzero (1 : transfer_structure_congruence p j) i
  have hC := membership_implies_property_scaled_grid_lattice (D_eta_l_embedded_null_and_separated h hG hd).2
  have weight_inverse_exists := O.relation_G_prime_and h hG 1 i
  have hy := lapply_decomposition h hG (D := D) (η := η) (l := l) i
  have add : ∀ᶠ n in atTop, fin_sum_inclusion (mf_truncation G n) (G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)) ⊞₂
      (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W)) =
      fin_sum_inclusion (mf_truncation G n) (G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index 1 i))) +
        fin_sum_inclusion (mf_truncation G n) (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W) := by
    filter_upwards [eventually_zero_at_top h hG (lapply_is_additive i), eventually_up_value h hG hd, eventually_valuation_shift h hG 1 i,
      eventually_valuation_vanishes h hG 1 i] with n a b c e
    rw [identity_coeff_at_index, ← hy, a, ← identity_coeff_at_index, b, c.2 _ hC, e]; ring
  have k : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (O.G' (apply_group_element_at_index 1 i)) (O.low_truncation_spectral_lift_constructions 1 i)
      (O.to_onnf_abbrev (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W)) := by
    have off := filter_membership_erase_index h hG 1 i
    have h₁ := O.bilinear_form_monotone_under_O (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W)
      (G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)))
    rw [hermitian_trace_form_symmetric, valuation_shifted_complement h hG] at h₁
    have h₂ := O.lower_bound_via_eventual_dominance h hG 1 i (r := j * log_ratio_expr η)
        (u := has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W) <| by
      filter_upwards [eventually_valuation_shift h hG 1 i, eventually_valuation_vanishes h hG 1 i] with n a c
      have predicate_from_base_condition := (partition_block.weight_inverse_exists (W := W) (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i)).witness_equivalence_under_condition.mp
        (partition_block.implies_block_move_decomposition (off (Finset.range n)))
      rw [valid_params_probabilistic_independence_bounds.additive_pairing (lift_sum_eq_zero _) (complement_in_top hC) predicate_from_base_condition.symm, a.2 _ hC, c,
        hermitian_trace_form_symmetric, inner_orthogonal_complement_zero (D_eta_l_embedded_null_and_separated h hG hd).1 hC (off _), hermitian_trace_form_symmetric,
        inner_orthogonal_complement_zero (partition_block.valid_implies_well_formed (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i)).2 (partition_block.top_tree_pullback_submodule _).2 (off _)]
      linarith
    rw [weight_inverse_exists.bilinear_form_tau_equivalence]
    linarith [weight_inverse_exists.determinant_increases_distance (O.to_onnf_abbrev (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W))]
  rw [O.h_val_lift_eq _ (lapply_is_additive i), hy, ← identity_coeff_at_index, (O.T.additive_inner_product_preserves_metric_and_group add).2, op_commutativity (O.to_onnf_abbrev _),
    weight_inverse_exists.between_add_n_identity k]

include hγ

theorem sub_unit_trivial (i i' : ℕ) :
    fin_sum_inclusion (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    fin_sum_inclusion (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (Finsupp.single i' 1 : finsupp_zmod_p p) ≠ 0 := by simp
  have e₁ : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index (1 : transfer_structure_congruence p j) i) = Finsupp.single i 1 := by rw [identity_coeff_at_index, coeff_of_single]
  have hd := endo_coeff_nonzero (1 : transfer_structure_congruence p j) i
  have hC := membership_implies_property_scaled_grid_lattice (D_eta_l_embedded_null_and_separated h hG hd).2
  have bilinear_form_neg_left := (bounded_fixed_set_nonempty_closed (mk_pair_via_embedding even_embedding 1 i)).1.box _ (membership_implies_property_scaled_grid_lattice (G_embedded_null_and_separated h hG hd).2) _ (partition_block.top_tree_pullback_submodule _).2
  have ideal_restriction := O.valuation_zero_on_filtration h hG hγ 1 i hd'
  have germ_at_zero := ((O.relation_G_prime_and h hG 1 i).bilinear_form_tau_equivalence _).1 ideal_restriction.1
  have cast_vec_int_to_rat := (digit_element_vanishing h hG 1 i).2
  have weierstrass_rhs_toK := O.valuation_nonneg_vanishing_condition h hG hγ hC (cast_vec_int_to_rat.mono fun n hn cartan_matrix_condition hB => (hn cartan_matrix_condition hB).1) hd'
  have pf := O.valuation_nonneg_vanishing_condition h hG hγ bilinear_form_neg_left (cast_vec_int_to_rat.mono fun n hn cartan_matrix_condition hB => (hn cartan_matrix_condition hB).2) hd'
  have combined_map_def : fin_sum_inclusion (O.Z.F 1 (Finsupp.single i 1)) (O.Z.F γ (Finsupp.single i' 1)) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with hi
    · subst hi; rw [O.Z.f_f_inner_product (γ := 1) (γ' := γ) (measurable_bdd_above_on_Ico.const 1) hγ hd']; simp
    · exact O.Z.f_f_indep_zero (γ := 1) (γ' := γ) (measurable_bdd_above_on_Ico.const 1) hγ (single_independent hi)
  have smooth_function_bound_prop : fin_sum_inclusion (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.f_h_inner_product (γ := γ) (γ' := 1) hγ (measurable_bdd_above_on_Ico.const 1) (lapply_is_additive i) (by simp)]; simp
    · rw [O.Z.f_h_vanishing_zero (γ := γ) (γ' := 1) hγ (measurable_bdd_above_on_Ico.const 1) (lapply_is_additive i) hd'
        (by simp [hi]), neg_zero]
  have weight_inverse_exists : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).top W) ⊞₂ O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W) =
      0 := by
    rw [← (O.T.additive_inner_product_preserves_metric_and_group ?_).2, partition_block.weight_inverse_exists]
    · exact finite_strict_complete_distance.chain_transfer_class.determinant_zero _
    filter_upwards [eventually_valuation_shift h hG 1 i, eventually_value h hG hd] with n a b
    rw [partition_block.weight_inverse_exists, inner_zero_right_normed_cone_structure_3, (is_property_of_construction 1 i).top, b, a.1]; ring
  have s := antipodal_inner_product_nonpos weight_inverse_exists (O.Z.F γ (Finsupp.single i' 1))
  have t₁ := additive_pairing (O.Z.F γ (Finsupp.single i' 1))
    (O.G' (apply_group_element_at_index 1 i) ⊞₂ O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index (1 : transfer_structure_congruence p j) i))) (O.to_onnf_abbrev (has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index 1 i))))
  have t₂ := additive_pairing (O.Z.F γ (Finsupp.single i' 1)) (O.G' (apply_group_element_at_index 1 i))
    (O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index (1 : transfer_structure_congruence p j) i)))
  have n₁ := additive_pairing (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.low_truncation_spectral_lift_constructions 1 i)
    (O.to_onnf_abbrev (lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) i)) ⊞₂ (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W))
  have n₂ := additive_pairing (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) (O.low_truncation_spectral_lift_constructions 1 i)
  rw [← quotient_top_decomposition O h hG, e₁] at t₁
  rw [e₁, hermitian_trace_form_symmetric (O.Z.F γ _) (O.Z.F 1 _), combined_map_def] at t₂
  rw [← quotient_complement_identity_element O h hG, ← quotient_complement_decomposition O h hG] at n₁
  rw [smooth_function_bound_prop, ← quotient_complement_identity_element O h hG] at n₂
  rw [hermitian_trace_form_symmetric] at ideal_restriction
  rw [hermitian_trace_form_symmetric (O.to_onnf_abbrev _), hermitian_trace_form_symmetric (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W))]
  constructor <;> linarith [ideal_restriction.2]

theorem lift_sum_formula (g : transfer_structure_congruence p j) (i i' : ℕ) :
    fin_sum_inclusion (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).top W)) (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    fin_sum_inclusion (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).neg_2 W)) (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have alg_hom_result : mk_pair_via_embedding even_embedding g i = (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).move (t_pow_r_eq _ even_embedding g) := by
    simp only [mk_pair_via_embedding, partition_block.move, map_one, mul_one]
  have hd' : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds i' : localization_at_prime_derivation_existence_localization p j) ≠ 0 := by rw [coeff_of_single]; simp
  have lift_upper_half_plane : O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g i')) = O.T.b.to_module_map g (O.Z.F γ (Finsupp.single i' 1)) := by
    rw [← coeff_of_single, O.transfer_map_on_scaled_filtration h hG hγ g hd']
  have etale_and_subring : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).top W) = O.T.b.to_module_map g (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).top W)) := by
    rw [O.T.group_action_commutes_with_limit, scalar_action_homomorphism_evaluation, alg_hom_result, (partition_block.move_top_equivariance _ _).1]
  have en : O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding g i).neg_2 W) = O.T.b.to_module_map g (O.to_onnf_abbrev ((mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).neg_2 W)) := by
    rw [O.T.group_action_commutes_with_limit, scalar_action_homomorphism_evaluation, alg_hom_result, (partition_block.move_top_equivariance _ _).2]
  rw [lift_upper_half_plane, etale_and_subring, en, distance_invariant_under_action_scaled_grid_lattice, distance_invariant_under_action_scaled_grid_lattice]; exact O.sub_unit_trivial h hG hγ i i'

end valuation_lift_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds

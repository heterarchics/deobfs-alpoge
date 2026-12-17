module

public import Proofs.valuation_lift_tree
import Proofs.scaled_grid_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}
variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j}

namespace valuation_lift_structure
variable (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : measurable_bdd_above_on_Ico p γ)
open scaled_grid_lattice

private theorem weight_self_box_sum (x y : W.M.F) : inner_product_form (x ⊞₂ y) x = norm_from_origin x ^ 2 + inner_product_form x y := by
  rw [inner_symm_normed_cone_structure, inner_product_form, norm_sq_expansion, dist_op_right]; ring
omit [W.IsDense] in
theorem quadratic_form_invariant_under_O (u : W.M.F) : norm_from_origin (O.to_onnf_abbrev u) = norm_from_origin u :=
  O.T.to_onnf_abbrev.determinant_preserves_norm u
omit [W.IsDense] in
theorem bilinear_form_monotone_under_O (u u' : W.M.F) : inner_product_form u u' ≤ inner_product_form (O.to_onnf_abbrev u) (O.to_onnf_abbrev u') :=
  O.T.to_onnf_abbrev.determinant_increases_distance u u'
include h hG
theorem nonneg_bilinear_under_dominated_growth {d : finsupp_zmod_p p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) u ≤ inner_product_form (select_good_mf G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ inner_product_form (O.to_onnf_abbrev u) (O.Z.F 1 d) := by
  rw [inner_symm_normed_cone_structure, O.valuation_lift d hd]
  exact O.T.inner_product_inequality_limit_limit_map_properties_3 (property_span h hG d) u (hu.mono fun n hn => sub_nonneg.2 hn)
theorem quadratic_form_of_ZF_equals_log_p {d : finsupp_zmod_p p} (hd : d ≠ 0) : norm_from_origin (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.valuation_lift d hd, O.T.norm_sq_of_shifted_projection (property_span h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [span_eventually_le_truncation d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_expansion_normed_cone_structure, span_discriminant_formula h hG hd hn, ← norm_sq_eq_sq_norm, self_evaluation_formula h hG n, inner_symm_normed_cone_structure,
    submodule_evaluation_formula h hG hn]
  ring_nf
theorem ZF_measure_univ_equals_log_p : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.f_f_inner_product (measurable_bdd_above_on_Ico.const 1) (measurable_bdd_above_on_Ico.const 1) (endo_coeff_nonzero (1 : transfer_structure_congruence p j) 0)
  erw [norm_sq_eq_sq_norm, O.quadratic_form_of_ZF_equals_log_p h hG (endo_coeff_nonzero _ 0)] at e
  simp [e, Measure.real]
theorem Z_property_of_G_prime {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) : O.Z.is_orthogonal_to_span (O.G' a) := by
  refine O.Z.nonneg_inner_product_implies_orthogonal (fun d hd => O.nonneg_bilinear_under_dominated_growth h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_up_value h hG ha, span_eventually_le_truncation d, finsupp_support_eventually_bounded_scaled_grid_lattice_3 a] with n e hn hs
    exact (e.trans (pairing_up_lift_eq_j_times_eta h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (finsupp_support_eventually_bounded_scaled_grid_lattice_3 a))
  have hs := (hn n le_rfl).2
  obtain ⟨top_relation, -, -, -, ideal_restriction⟩ := main_construction_properties_probabilistic_independence_bounds_3 h hG (conditional_lift_independence.identity_preserves_degree n)
  have := (top_relation.step_partition_characterization _).1 (ideal_restriction a ha hs)
  rw [canonical_truncated_mf, inner_symm_normed_cone_structure _ (select_good_mf G _ n), pairing_up_lift_eq_j_times_eta h hG le_rfl ha hs] at this
  rw [O.h_val_lift_eq φ hφ, vanishing_single_implies_eq h hG hφ fun i hi => (hn i hi).1, kernel_constrained_mf]
  refine le_trans ?_ ((additive_pairing _ _ _).trans (O.bilinear_form_monotone_under_O _ _))
  rw [inner_symm_normed_cone_structure, pairing_up_lift_eq_j_times_eta h hG inf_le_right ha hs]
  linarith
theorem Z_property_of_transformed {y : W.M.F} (hy : independent_of_all p j y) : O.Z.is_orthogonal_to_span (O.to_onnf_abbrev y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have and_subspace_intersection_trivial : ∀ n, Disjoint (character_set_range (p ^ (j + 1)) even_embedding n) I := fun n =>
    Finset.disjoint_left.2 (by simp [character_set_range, hoff])
  refine O.Z.nonneg_inner_product_implies_orthogonal (fun d hd => O.nonneg_bilinear_under_dominated_growth h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [span_eventually_le_truncation d] with n hn
    rw [← bottom_equals h hG,
      inner_disjoint_support_zero (and_subspace_intersection_trivial n) (independence_support_nonneg h hG bot_le).1 (conditional_lift_independence.submodule_in_support h hG bot_le) hI,
      inner_disjoint_support_zero (and_subspace_intersection_trivial n) (independence_support_nonneg h hG hn).1 (conditional_lift_independence.submodule_in_support h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.h_val_lift_eq φ hφ, inner_symm_normed_cone_structure]
  exact (inner_disjoint_support_zero (and_subspace_intersection_trivial d₀) (support_and_finset_coverage h hG hφ).1 ((support_and_finset_coverage h hG hφ).2 _ fun i hi =>
    hd₀ i (by simpa using hi)) hI).ge.trans (O.bilinear_form_monotone_under_O _ _)
theorem relation_G_prime_and (g : transfer_structure_congruence p j) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (O.G' (no_bad_pair_up_to_r g i)) (O.low_truncation_spectral_lift_constructions g i) := by
  have hV := eventually_decomposition_erase h hG g i
  have mem_bot_filter : is_admissible_packing (mf_truncation G) fun n => lift_to_module_element G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i)) :=
    (box_sum_membership (mf_truncation G) 0).congr (hV.mono fun n hn => by rw [midpoint_zero_left, hn, op_commutativity])
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, low_truncation_spectral_lift_constructions, op_commutativity, O.T.low_add_eq_add_low (erase_index_monotonicity h hG g i) mem_bot_filter (hV.mono fun n hn => by
    rw [op_commutativity, hn, norm_sq_eq_sq_norm, norm_sq_expansion, weight_self_box_sum, op_commutativity, weight_self_box_sum, inner_symm_normed_cone_structure]; ring),
    ← O.T.limit_of_reference_is_zero]
  exact O.T.limit_respects_eventual_equality mem_bot_filter (hV.mono fun n hn => (op_commutativity _ _).trans hn.symm)
theorem lower_bound_via_eventual_dominance (g : transfer_structure_congruence p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ inner_product_form (lift_to_module_element G g ((Finset.range n).erase i)) u - inner_product_form (mf_truncation G n) u) :
    r ≤ inner_product_form (O.to_onnf_abbrev u) (O.low_truncation_spectral_lift_constructions g i) := by
  rw [inner_symm_normed_cone_structure, low_truncation_spectral_lift_constructions]
  exact O.T.inner_product_inequality_limit_limit_map_properties_3 (erase_index_monotonicity h hG g i) u hu
theorem relation_and_orthogonality_of_G_prime (g : transfer_structure_congruence p j) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (O.G' (no_bad_pair_up_to_r g i)) (O.low_truncation_spectral_lift_constructions g i) ∧
    ∀ u, (mk_pair_via_embedding even_embedding g i).twisted_all_steps_in_complement W u →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (O.G' (no_bad_pair_up_to_r g i)) (O.low_truncation_spectral_lift_constructions g i) (O.to_onnf_abbrev u) ∧ inner_product_form (O.G' (no_bad_pair_up_to_r g i)) (O.to_onnf_abbrev u) = 0 := by
  have top_relation := O.relation_G_prime_and h hG g i
  refine ⟨top_relation, fun u hu => ?_⟩
  have approx_comap_prop := up_embedded_null_and_separated h hG (endo_coeff_nonzero g i)
  have h₁ := (inner_orthogonal_complement_zero approx_comap_prop.1 (membership_implies_property_scaled_grid_lattice approx_comap_prop.2) hu).ge.trans (O.bilinear_form_monotone_under_O _ u)
  have h₂ := O.lower_bound_via_eventual_dominance h hG g i ((eventually_evaluation_agreement h hG hu).mono fun n hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := top_relation.determinant_increases_distance (O.to_onnf_abbrev u)
  rw [inner_symm_normed_cone_structure] at h₃
  exact ⟨(top_relation.step_partition_characterization _).2 (by rw [inner_symm_normed_cone_structure]; linarith), by linarith⟩
theorem norm_eq_add_of_nonzero {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) : O.to_onnf_abbrev (lift_one_plus G (lift_to_zmod_p_pow a)) = O.G' a ⊞₂ O.Z.F 1 (reduce_mod_p_probabilistic_independence_bounds_3 a) := by
  obtain ⟨g, rfl⟩ := exists_polynomial_evaluating_to_element ha
  have key : ∀ᶠ n in atTop, lift_one_plus G (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) ⊞₂ mf_truncation G n =
      select_good_mf G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 0)}) n ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) := by
    filter_upwards [eventually_coincides_with_range_span h hG g, eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g, eventually_gt_atTop 0] with n hV hg h0
    have k_nonneg := Finset.mem_range.2 h0
    erw [equals_probabilistic_independence_bounds_3 h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, conditional_lift_independence.product_expansion_via_conditional_lift,
      hV.2, lift_to_module_element,
      op_commutativity, (conditional_lift_independence.product_map_single_coord_update (conditional_lift_independence.independence_of_family_from_finset g _)
        (fun k _ => conditional_lift_independence.grid_endpoint_in_set h hG (c := False) (conditional_lift_independence.composed_map_independence g k)) k_nonneg
        (conditional_lift_independence.pairwise_relation_under_independent_L h hG (c' := True) (conditional_lift_independence.composed_map_independence g 0))).2,
      (conditional_lift_independence.product_map_single_coord_update (conditional_lift_independence.independence_of_family_from_finset g _)
        (fun k _ => conditional_lift_independence.grid_endpoint_in_set h hG (c := k ∈ ({0} : Finset ℕ))
          (conditional_lift_independence.composed_map_independence g k)) k_nonneg
        (conditional_lift_independence.pairwise_relation_under_independent_L h hG (c' := False) (conditional_lift_independence.composed_map_independence g 0))).2]
    exact finset_sum_congr_modular_pair_constructions fun k _ => by split_ifs <;> simp_all [conditional_lift_independence.def_height_bounds_and_constructions_3, op_commutativity]
  have e := O.T.low_add_eq_add_low (property_span h hG (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 0))) ((box_sum_membership _ _).congr key) (by
    filter_upwards [key, span_eventually_le_truncation (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 0)), eventually_direct_sum_value h hG ha, eventually_up_value h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, op_commutativity _ (mf_truncation G n), inner_symm_normed_cone_structure, weight_self_box_sum, ← norm_sq_eq_sq_norm, self_evaluation_formula h hG n, e₁,
      submodule_evaluation_formula h hG hB, e₂])
  rw [O.valuation_lift _ ha, op_commutativity, e, ← O.T.limit_respects_eventual_equality (box_sum_membership _ _) key]
  exact O.T.homogeneous_system_logHeight_bound _
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds

module

public import Proofs.good_function_norm_structure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds probabilistic_independence_bounds.modular_pair_constructions
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l η' l' : ℝ} {D : dense_data_structure W}
  {G : modular_function_space W j}

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem structure_good_function.apply_satisfies (hΦ : structure_good_function O η' l' u Φ) : is_nonpositive_on_special_set Φ := by
  obtain ⟨Ξ, h_dense_subspace, R⟩ := dense_subfield_exists W j 2
  have a := weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := upper_bound_nnreal η' l') (min_gap_measure_property (p := p) η' l')
  have b := weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := upper_bound_nnreal η' l') (measurable_bdd_above_on_Ico.const (p := p) 0)
  have two := distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one
  have Z_satisfies_relation : corner_distance_structure Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.indep_implies_determined (binary_op_additivity (weight_family_is_admissible a).eqv (weight_family_is_admissible b).eqv two.unit_interval_measure))).trans hΦ.Z_satisfies_relation
  simpa using Z_satisfies_relation.apply_satisfies R.top_relation ((relation_set_nonempty R.top_relation).box _ (R.coprimality_of_weighted_element D a two_pos) _
    (R.coprimality_of_weighted_element D b one_lt_two)) (convolution_of_equidistributed_pair (weight_family_is_admissible a) (weight_family_is_admissible b) two.unit_interval_measure) R.inv 0
private theorem product_index_shift_identity (i : ℕ) : no_bad_pair_up_to_r (transvection_even_odd_pair p j i * double_swap_composite p j i) 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) ∧
    no_bad_pair_up_to_r (transvection_even_odd_pair p j i * double_swap_composite p j i) 1 = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) := by
  rw [composition_action_on_element, composition_action_on_element, (eval_double_swap_swaps_four_indices i).1, (eval_double_swap_swaps_four_indices i).2.1]
  exact ⟨(eval_swap_adds_at_two_indices i).1, (eval_swap_adds_at_two_indices i).2.1⟩
include h hG
theorem structure_good_function.move (hΦ : structure_good_function O η' l' u Φ) (g : transfer_structure_congruence p j) :
    density_x _ even_embedding g • Φ ∈ closure_weighted_set G g {0, 1} (upper_bound_nnreal η' l') ∧
    O.to_onnf_abbrev (density_x _ even_embedding g • Φ) = operator_T_N_F_good_function_structure O η' l' (no_bad_pair_up_to_r g 0) (no_bad_pair_up_to_r g 1) ∧
      (mk_pair_element g 0 1).is_pull_family (density_x _ even_embedding g • Φ) := by
  refine ⟨by simpa using closure_weighted_set.move h hG hΦ.curry_pair g, ?_, by simpa [partition_block.is_pull_family, mk_pair_element] using hΦ.on⟩
  rw [valuation_lift_structure.to_onnf_abbrev, ← scalar_action_homomorphism_evaluation, ← O.T.group_action_commutes_with_limit, ← valuation_lift_structure.to_onnf_abbrev, hΦ.to_onnf_abbrev, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure,
    ← g_prime_commutes_with_embedding h hG g (teichmuller_nonzero 0), ← g_prime_commutes_with_embedding h hG g (teichmuller_nonzero 1),
    ← O.morphism_act_step_compat h hG (min_gap_measure_property η' l') g (teichmuller_nonzero 0)]
  simp only [group_action_on_matroid.to_module_map, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.map_preserves_smul]
theorem box_product_shift_identity (i : ℕ) :
    operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3)) ⊞₂
                                           operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds (2 * i + 3)) =
      operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1) ⊞₂ operator_T_N_F_good_function_structure O η' l' (single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds (2 * i + 3)) := by
  have hψ := min_gap_measure_property (p := p) η' l'
  have phi_from_scaled : ∀ {a b : finsupp_zmod_p_pow p j}, reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0 → reduce_mod_p_probabilistic_independence_bounds_3 b ≠ 0 →
      O.Z.is_orthogonal_to_span (upper_bound_nnreal η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.orthogonal_set_is_nonempty.cone.smul _ _ (commutator_in_subgroup O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := eval_shift_adds_at_zero_one (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j), reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds (2 * i + 2) : finsupp_zmod_p_pow p j)] := independence_of_family_from_finset 1 (by omega)
  have rel_update := independence_of_family_from_finset (transvection_zero_one_pair p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := box_product_lift_identity (O := O) h hG (transvection_zero_one_pair p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at rel_update
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), lift_to_zmod_p_pow, lift_to_zmod_p_pow, binary_form_additive,
    binary_form_additive] at sh
  rw [operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, F_gamma_d_dprime_add_distrib hψ (phi_from_scaled (b₀ ▸ endo_coeff_nonzero _ 0) (b₁ ▸ endo_coeff_nonzero _ 1))
      (phi_from_scaled (teichmuller_nonzero _) (teichmuller_nonzero _)) rel_update (i := 0) (by simp [coeff_map_additive, coeff_of_single])
      (by simp [coeff_of_single]),
    F_gamma_d_dprime_add_distrib hψ (phi_from_scaled (teichmuller_nonzero _) (teichmuller_nonzero _)) (phi_from_scaled (teichmuller_nonzero _) (teichmuller_nonzero _))
      base (i := 0) (by simp [coeff_of_single]) (by simp [coeff_of_single]), coeff_map_additive, O.Z.f_add_indep_swap hψ base,
    ← smul_dist_add, ← smul_dist_add, sh]
  have up := (hG.G_up_properties h j.le_succ).2.1
  have e := convolution_monotone_in_le (group_up_property h hG) (group_up_property h hG) (group_up_property h hG).eqv (group_up_property h hG).eqv up up _ _
    ((distinct_cosets_dependence_pair zero_ne_one).shifted_pair (distinct_cosets_dependence_pair (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (cosets_disjoint (by omega))).unit_interval_measure
  congr 2
  exact (congrArg O.to_onnf_abbrev e).trans (box_product_lift_identity h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem structure_good_function.flat (hΦ : structure_good_function O η' l' u Φ) (i : ℕ) :
    density_x _ even_embedding (transvection_even_odd_pair p j i * double_swap_composite p j i) • Φ ⊞₂ density_x _ even_embedding (double_swap_composite p j i) • Φ =
      Φ ⊞₂ density_x _ even_embedding (double_swap_composite p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := eval_shift_adds_at_zero_one (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := eval_double_swap_swaps_four_indices (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := product_index_shift_identity (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (transvection_even_odd_pair p j i * double_swap_composite p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (double_swap_composite p j i)
  have pB := closure_weighted_set.q0_pow_2b_minus_1 h hG (span_pair_independent_of_indices (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have exponential_growth_bounds_4 := closure_weighted_set.q0_pow_2b_minus_1 h hG (span_pair_independent_of_indices (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := closure_weighted_set.q0_pow_2b_minus_1 h hG (span_pair_independent_of_indices (g' := 1) c₀ c₁) m₂
  set s : Finset ℕ := {0, 1} ∪ {2 * i + 2, 2 * i + 3}
  have z₀ : 0 ∈ s := by simp [s]
  have z₁ : 1 ∈ s := by simp [s]
  have w₀ : 2 * i + 2 ∈ s := by simp [s]
  have w₁ : 2 * i + 3 ∈ s := by simp [s]
  have sp : multiplicative_submultiplicative (transvection_zero_one_pair p j i) s = multiplicative_submultiplicative 1 s := by
    refine span_mutual_containment_equality (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | rfl | rfl
    · rw [b₀]; exact add_mem (mem_supported_iff_support_subset 1 z₀) (mem_supported_iff_support_subset 1 w₀)
    · rw [b₁]; exact add_mem (mem_supported_iff_support_subset 1 z₁) (mem_supported_iff_support_subset 1 w₁)
    · rw [B₂]; exact mem_supported_iff_support_subset 1 w₀
    · rw [B₃]; exact mem_supported_iff_support_subset 1 w₁
    · have m := sub_mem (mem_supported_iff_support_subset (transvection_zero_one_pair p j i) z₀) (mem_supported_iff_support_subset _ w₀)
      rwa [b₀, B₂, add_sub_cancel_right] at m
    · have m := sub_mem (mem_supported_iff_support_subset (transvection_zero_one_pair p j i) z₁) (mem_supported_iff_support_subset _ w₁)
      rwa [b₁, B₃, add_sub_cancel_right] at m
    · exact (B₂ ▸ mem_supported_iff_support_subset (transvection_zero_one_pair p j i) w₀ :)
    · exact (B₃ ▸ mem_supported_iff_support_subset (transvection_zero_one_pair p j i) w₁ :)
  have L := closure_weighted_set.closure_subset_2 (closure_weighted_set.q0_pow_2b_minus_1 h hG sp (closure_weighted_set.box h hG (by simp) pB exponential_growth_bounds_4))
  rw [← dist_eq_zero, ← (box_map_isometry_preserves_structure h hG O.T L (closure_weighted_set.closure_subset_2 (closure_weighted_set.box h hG (by simp) hΦ.curry_pair n₁))).1,
    (box_map_isometry_preserves_structure h hG O.T (closure_weighted_set.closure_subset_2 pB) (closure_weighted_set.closure_subset_2 exponential_growth_bounds_4)).2.1,
    (box_map_isometry_preserves_structure h hG O.T (closure_weighted_set.closure_subset_2 hΦ.curry_pair) (closure_weighted_set.closure_subset_2 n₁)).2.1, dist_eq_zero]
  change O.to_onnf_abbrev _ ⊞₂ O.to_onnf_abbrev _ = O.to_onnf_abbrev _ ⊞₂ O.to_onnf_abbrev _
  rw [g₁, g₂, hΦ.to_onnf_abbrev, f₀, f₁, c₀, c₁, box_product_shift_identity h hG]
theorem structure_good_function.span_implies (hΦ : structure_good_function O η' l' u Φ) : stabilizer_of_coloring (case_q_with_r_or_x p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, h_integrable_15⟩ := exists_new_index_pair (p := p) (j := j) I
  have tail_span := h_integrable_15 i le_rfl
  obtain ⟨-, -, a₂⟩ := eval_swap_adds_at_two_indices (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := eval_double_swap_swaps_four_indices (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := product_index_shift_identity (p := p) (j := j) i
  have weighted_function_construction := distinct_cosets_dependence_pair (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : product_finite_type → Γ}, loc_action γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have lqlam_eq_j := keep hγ
  have mul_W_is_zero := keep (Renaming.renaming_fixes_independent_probabilistic_independence_bounds hI tail_span.symm weighted_function_construction.indep_implies_depends_on)
  have h_double_swap_relation := pair_element_is_join_of_evals (double_swap_composite p j i) zero_ne_one
  rw [c₀, c₁] at h_double_swap_relation
  have h_empty_support : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j (2 * i + 2) (2 * i + 3)) (density_x _ even_embedding (double_swap_composite p j i) • Φ) :=
    membership_iff_modular_pair_constructions.1 ((partition_block.boundary_relation_iff (h_double_swap_relation.symm.trans weighted_function_construction.is) (pair_element_equals_construction (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have pair_is_relation := pair_element_is_join_of_evals (transvection_even_odd_pair p j i * double_swap_composite p j i) zero_ne_one
  rw [f₀, f₁, lift_to_zmod_p_pow, lift_to_zmod_p_pow, binary_form_additive, binary_form_additive] at pair_is_relation
  have h_swap_preserves_span := pair_element_equals_construction (g := transvection_even_odd_pair p j i * double_swap_composite p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [composition_action_on_element, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [composition_action_on_element, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [composition_action_on_element, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have adjoin_fixed_by_automorphism := group_action_fixed_point_modular_pair_constructions (hΦ.move h hG _).2.2 (fun ω => pair_is_relation ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (lqlam_eq_j ω)) (congrArg Prod.fst (mul_W_is_zero ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (lqlam_eq_j ω)) (congrArg Prod.snd (mul_W_is_zero ω))))
    fun a b e => h_swap_preserves_span ▸ renaming_preserves_relation_disjoint hI tail_span (h_swap_preserves_span ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_add_distributive] at e
  rw [adjoin_fixed_by_automorphism, h_empty_support γ I hI tail_span, hΦ.flat h hG i] at e
  have off := hΦ.on.sqrt_2 (W := W) (cosets_disjoint (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (dist_add_complement_eq (hΦ.apply_satisfies.g _) (membership_iff_modular_pair_constructions.2 h_empty_support) (second_membership_iff.2 (off.g hI tail_span))
    (second_membership_iff.2 off)).1
  rw [op_commutativity _ (γ • Φ), op_commutativity _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm

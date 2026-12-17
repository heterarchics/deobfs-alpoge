module
public import Proofs.cat0_midpoint_bounds
public import Proofs.field_isometry_condition
public import Proofs.quotient_seminorm_projection
public import Proofs.finset_sum_pair_ops

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

theorem bilinear_form_monotonicity_field_galois_approximation (hI : isometry_on_units h) (p : place_type_measure_minkowski_constructions L) {Γ Δ : Type} [Fintype Γ] {E : product_finite_type → Γ} (hE : uniform_random_variable E)
    {Z : product_finite_type → Δ} (hi : Indep E Z) {q y : h.W.M.F} (hq : stabilizer_of_coloring Z q) (zero_character_bounded_denominator : is_nonpositive_on_special_set q) (hy : stabilizer_of_coloring Z y)
    (hy0 : is_nonpositive_on_special_set y) (t : ℝ≥0) :
    (h.pair_equiv_fin_mul p).b y ((h.pair_equiv_fin_mul p).base_point (q ⊞₂ t • kernel_quotient_path_construction h.W E)) ≤ (h.pair_equiv_fin_mul p).b y ((h.pair_equiv_fin_mul p).base_point q) := by
  classical
  haveI : h.W.IsDense := Ext.is_dense_field_ext h.toExt
  obtain ⟨B, h_sup_le_sup, h_omega_bound_2⟩ := uniform_random_variable.indep_implies_exists_basis hE hi
  have hFE : kernel_quotient_path_construction h.W E = B.top h.W := by
    unfold kernel_quotient_path_construction partition_block.top
    rw [h_sup_le_sup]
  rw [hFE]
  have hcone := Ext.norm_add_nonneg_smul h.toExt
  have nonpos_on_special_7 : is_nonpositive_on_special_set (B.top h.W) := (B.apply_satisfies (W := h.W)).1
  have h_nonpos_special_7 : is_nonpositive_on_special_set (B.tag_negate h.W) := (B.apply_satisfies (W := h.W)).2
  have valuation_bound_submodule_2 : is_nonpositive_on_special_set (0 : h.W.M.F) := by
    have h0 := hcone.2.2 0 _ nonpos_on_special_7
    rwa [normed_smul_metric_space.zero_smul'] at h0
  set 𝒦 : Set h.W.M.F := {x | is_nonpositive_on_special_set x ∧ B.is_pull_family x}
  have cone_indep_bounds : convex_cone_with_addition 𝒦 := by
    refine ⟨⟨valuation_bound_submodule_2, (bounded_fixed_set_nonempty_closed (X := h.W.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨hcone.2.2 c x hx.1, (bounded_fixed_set_nonempty_closed (X := h.W.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨hcone.2.1 x x' hx.1 hx'.1, (bounded_fixed_set_nonempty_closed (X := h.W.M.F) B).1.box x hx.2 x' hx'.2⟩
  have h_special_set_pull : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ B.is_pull_family x := fun x hx => hx
  have top_nonneg : (B.top h.W).step_mean = 0 := nonpos_on_special_7.step_mean
  have h_step_mean_zero_8 : (B.tag_negate h.W).step_mean = 0 := h_nonpos_special_7.step_mean
  have smul_top_in_k : t • B.top h.W ∈ 𝒦 := cone_indep_bounds.smul t _ ⟨nonpos_on_special_7, (partition_block.top_tree_pullback_submodule (W := h.W) B).1⟩
  have h_smul_mem : t • B.tag_negate h.W ∈ 𝒦 := cone_indep_bounds.smul t _ ⟨h_nonpos_special_7, (partition_block.top_tree_pullback_submodule (W := h.W) B).2⟩
  have twisted_steps : B.twisted_all_steps_in_complement h.W q := stabilizer_of_coloring.sqrt_2 hq h_omega_bound_2
  have twisted_all_steps_3 : B.twisted_all_steps_in_complement h.W (0 : h.W.M.F) := stabilizer_of_coloring.sqrt_2 ((fixed_set_of_cocycle_nonempty_closed Z).1.zero) h_omega_bound_2
  have h_valuation_bound_4 : B.twisted_all_steps_in_complement h.W y := stabilizer_of_coloring.sqrt_2 hy h_omega_bound_2
  have H_product_rule := pythagorean_set_decomposition cone_indep_bounds h_special_set_pull smul_top_in_k h_smul_mem twisted_steps twisted_all_steps_3
  have h_dual_compatibility := pythagorean_set_decomposition cone_indep_bounds h_special_set_pull smul_top_in_k smul_top_in_k twisted_steps twisted_all_steps_3
  have hnt : B.tag_negate h.W ⊞₂ B.top h.W = 0 := modular_pair_constructions.add_top_eq_zero (W := h.W) B
  have hsq : norm_from_origin (B.tag_negate h.W) ^ 2 + norm_from_origin (B.top h.W) ^ 2 + 2 * inner_product_form (B.tag_negate h.W) (B.top h.W) = 0 := by
    rw [← norm_sq_expansion, hnt, norm_zero_normed_cone_structure_3]; ring
  have h_inner_le_norm_prod : |inner_product_form (B.tag_negate h.W) (B.top h.W)| ≤ norm_from_origin (B.tag_negate h.W) * norm_from_origin (B.top h.W) := inner_le_norm_mul_norm_normed_cone_structure_3 _ _
  have hnn : norm_from_origin (B.tag_negate h.W) = norm_from_origin (B.top h.W) := by
    have independent_on_Z : -(norm_from_origin (B.tag_negate h.W) * norm_from_origin (B.top h.W)) ≤ inner_product_form (B.tag_negate h.W) (B.top h.W) := by
      linarith [neg_abs_le (inner_product_form (B.tag_negate h.W) (B.top h.W))]
    have exp_nilpotent_intertiner : (norm_from_origin (B.tag_negate h.W) - norm_from_origin (B.top h.W)) ^ 2 =
        norm_from_origin (B.tag_negate h.W) ^ 2 + norm_from_origin (B.top h.W) ^ 2 - 2 * (norm_from_origin (B.tag_negate h.W) * norm_from_origin (B.top h.W)) := by ring
    have h1 : (norm_from_origin (B.tag_negate h.W) - norm_from_origin (B.top h.W)) ^ 2 ≤ 0 := by
      rw [exp_nilpotent_intertiner]; linarith [hsq, independent_on_Z]
    have h2 : norm_from_origin (B.tag_negate h.W) - norm_from_origin (B.top h.W) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have h_inner_neg_sq : inner_product_form (B.top h.W) (B.tag_negate h.W) = -norm_from_origin (B.top h.W) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [inner_symm_normed_cone_structure]; linarith
  have hsum : t • B.tag_negate h.W ⊞₂ t • B.top h.W = 0 := by rw [← smul_dist_add, hnt, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  have hx0 : (q ⊞₂ t • B.top h.W).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, zero_character_bounded_denominator.step_mean, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, top_nonneg]; ring
  have hu0 : (t • B.tag_negate h.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h_step_mean_zero_8, mul_zero]
  have h_u_prime_ne_zero : (t • B.top h.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, top_nonneg, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((h.pair_equiv_fin_mul p).base_point (c • t • B.tag_negate h.W)) ((h.pair_equiv_fin_mul p).base_point (c • t • B.top h.W)) =
      c * dist (t • B.tag_negate h.W) (t • B.top h.W) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.tag_negate h.W) (t • B.top h.W) =
        dist ((c * t) • B.tag_negate h.W) ((c * t) • B.top h.W) := by
      rw [normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, normed_smul_metric_space.zero_smul', normed_smul_metric_space.zero_smul', dist_self, dist_self]
    · have h_a_pos : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (path_x.F (Setoid.ker E)).is_admissible_path_admissible_path_inner_product := kernel_quotient_valid hE.1
      have hxn : ((path_x.transcendence_degree ⊤ B.I).move B.g.1).is_admissible_path_admissible_path_inner_product := (top_level_finset_satisfies_property B.I).move B.g.2
      have h_adjoin_top : B.top h.W = h.W.F (path_x.F (Setoid.ker E)) := by
        unfold partition_block.top; rw [h_sup_le_sup]
      have h_tag_negate : B.tag_negate h.W = h.W.F ((path_x.transcendence_degree ⊤ B.I).move B.g.1) := by
        unfold partition_block.tag_negate indexed_module_construction
        rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action _ _ (top_level_finset_satisfies_property B.I)]
      obtain ⟨tendsto_to_zero_transverse_tendsto, hIn⟩ := hxn
      obtain ⟨pair_of_type, h_index_2⟩ := hxt
      have hpn : (((path_x.transcendence_degree ⊤ B.I).move B.g.1).scaling ((c * t : ℝ≥0) : ℝ)).is_admissible_path_admissible_path_inner_product := ⟨tendsto_to_zero_transverse_tendsto, hIn.scaling h_a_pos⟩
      have existence_special_eigenvector : ((path_x.F (Setoid.ker E)).scaling ((c * t : ℝ≥0) : ℝ)).is_admissible_path_admissible_path_inner_product := ⟨pair_of_type, h_index_2.scaling h_a_pos⟩
      have hsn : (c * t) • B.tag_negate h.W = h.W.F (((path_x.transcendence_degree ⊤ B.I).move B.g.1).scaling ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_tag_negate, h.W.scale (c * t) _ ha ⟨tendsto_to_zero_transverse_tendsto, hIn⟩]
      have hst : (c * t) • B.top h.W = h.W.F ((path_x.F (Setoid.ker E)).scaling ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_adjoin_top, h.W.scale (c * t) _ ha ⟨pair_of_type, h_index_2⟩]
      have hm1 : ((c * t) • B.tag_negate h.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h_step_mean_zero_8, mul_zero]
      have exponential_inverse_for_level_two : ((c * t) • B.top h.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, top_nonneg, mul_zero]
      have key := hI p _ _ hpn existence_special_eigenvector
      rw [← hsn, ← hst, zero_component_implies_identity_additive_combinatorics_sieve hm1, zero_component_implies_identity_additive_combinatorics_sieve exponential_inverse_for_level_two] at key
      exact key
  have hip : inner_product_form (q ⊞₂ t • B.top h.W) (t • B.tag_negate h.W) + inner_product_form (q ⊞₂ t • B.top h.W) (t • B.top h.W) = 0 := by
    have e1 : inner_product_form (q ⊞₂ t • B.top h.W) (t • B.tag_negate h.W) = inner_product_form (t • B.top h.W) (t • B.tag_negate h.W) + inner_product_form q 0 := by
      rw [op_commutativity q, ← H_product_rule.2.1, op_zero_right]
    have e2 : inner_product_form (q ⊞₂ t • B.top h.W) (t • B.top h.W) = inner_product_form (t • B.top h.W) (t • B.top h.W) + inner_product_form q 0 := by
      rw [op_commutativity q, ← h_dual_compatibility.2.1, op_zero_right]
    have e0 : inner_product_form q (0 : h.W.M.F) = 0 := by
      have := smul_invariant_dist (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, normed_smul_metric_space.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, smul_invariant_dist, smul_invariant_dist, h_inner_neg_sq, norm_sq_eq_sq_norm]; ring
  have h_y_le_u_sq : inner_product_form y (t • B.tag_negate h.W) = 0 := by
    rw [inner_symm_normed_cone_structure]; exact inner_orthogonal_complement_zero h_smul_mem.1 h_smul_mem.2 h_valuation_bound_4
  have h_rk_apply : (q ⊞₂ t • B.top h.W) ⊞₂ t • B.tag_negate h.W = q := by
    have := H_product_rule.2.2
    rw [op_zero_right, op_zero_right] at this
    rw [op_commutativity q, this, op_commutativity (t • B.top h.W), hsum, midpoint_zero_left]
  have key := bilinear_shift_identity (h.pair_equiv_fin_mul p) hx0 hu0 h_u_prime_ne_zero hy0.step_mean hsum hiso hip
  rw [h_y_le_u_sq, add_zero, h_rk_apply] at key
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation

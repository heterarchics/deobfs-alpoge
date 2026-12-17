module
public import Proofs.midpoint_variance_bounds
public import Proofs.field_isometry_surjection
public import Proofs.quotient_seminorm_projection
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

theorem bilinear_form_monotonicity_field_galois_approximation (hI : isometry_on_units h) (p : transcendental_witness L) {Γ Δ : Type} [Fintype Γ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E)
    {Z : saturation_set → Δ} (hi : Indep E Z) {q y : h.W.M.F} (hq : stabilizer_of_coloring Z q) (zero_character_bounded_denominator : is_nonpositive_on_special_set q) (hy : stabilizer_of_coloring Z y)
    (hy0 : is_nonpositive_on_special_set y) (t : ℝ≥0) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (q ⊞₂ t • gamma_condition h.W E)) ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one q) := by
  classical
  haveI : h.W.IsDense := Ext.is_dense_field_ext h.toExt
  obtain ⟨B, h_sup_le_sup, h_omega_bound⟩ := proper_analytic_action_data.dep_surjective_index hE hi
  have hFE : gamma_condition h.W E = B.top h.W := by
    unfold gamma_condition partition_block.top
    rw [h_sup_le_sup]
  rw [hFE]
  have hcone := Ext.norm_add_nonneg_smul h.toExt
  have nonpos_on_special_3 : is_nonpositive_on_special_set (B.top h.W) := (B.valid_implies_well_formed (W := h.W)).1
  have h_nonpos_special_4 : is_nonpositive_on_special_set (B.neg_2 h.W) := (B.valid_implies_well_formed (W := h.W)).2
  have valuation_bound_submodule_2 : is_nonpositive_on_special_set (0 : h.W.M.F) := by
    have h0 := hcone.2.2 0 _ nonpos_on_special_3
    rwa [normed_smul_metric_space.zero_smul'] at h0
  set 𝒦 : Set h.W.M.F := {x | is_nonpositive_on_special_set x ∧ B.is_pull_family x}
  have cone_indep_bounds : convex_cone_with_addition 𝒦 := by
    refine ⟨⟨valuation_bound_submodule_2, (bounded_fixed_set_nonempty_closed (X := h.W.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨hcone.2.2 c x hx.1, (bounded_fixed_set_nonempty_closed (X := h.W.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨hcone.2.1 x x' hx.1 hx'.1, (bounded_fixed_set_nonempty_closed (X := h.W.M.F) B).1.box x hx.2 x' hx'.2⟩
  have h_special_set_pull : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ B.is_pull_family x := fun x hx => hx
  have top_nonneg : (B.top h.W).step_mean = 0 := nonpos_on_special_3.step_mean
  have h_step_mean_zero_5 : (B.neg_2 h.W).step_mean = 0 := h_nonpos_special_4.step_mean
  have smul_top_in_k : t • B.top h.W ∈ 𝒦 := cone_indep_bounds.smul t _ ⟨nonpos_on_special_3, (partition_block.top_tree_pullback_submodule (W := h.W) B).1⟩
  have h_smul_mem_2 : t • B.neg_2 h.W ∈ 𝒦 := cone_indep_bounds.smul t _ ⟨h_nonpos_special_4, (partition_block.top_tree_pullback_submodule (W := h.W) B).2⟩
  have twisted_steps : B.bounded_prime_predicate h.W q := stabilizer_of_coloring.identity_lift_in_equivalence_class hq h_omega_bound
  have twisted_all_steps_3 : B.bounded_prime_predicate h.W (0 : h.W.M.F) := stabilizer_of_coloring.identity_lift_in_equivalence_class ((fixed_set_of_cocycle_nonempty_closed Z).1.zero) h_omega_bound
  have h_valuation_bound_4 : B.bounded_prime_predicate h.W y := stabilizer_of_coloring.identity_lift_in_equivalence_class hy h_omega_bound
  have H_product_rule := pythagorean_set_decomposition cone_indep_bounds h_special_set_pull smul_top_in_k h_smul_mem_2 twisted_steps twisted_all_steps_3
  have h_dual_compatibility := pythagorean_set_decomposition cone_indep_bounds h_special_set_pull smul_top_in_k smul_top_in_k twisted_steps twisted_all_steps_3
  have hnt : B.neg_2 h.W ⊞₂ B.top h.W = 0 := modular_pair_constructions.add_top_eq_zero (W := h.W) B
  have hsq : p_adic_norm_formula (B.neg_2 h.W) ^ 2 + p_adic_norm_formula (B.top h.W) ^ 2 + 2 * fin_sum_inclusion (B.neg_2 h.W) (B.top h.W) = 0 := by
    rw [← norm_sq_expansion, hnt, norm_zero_normed_cone_structure_3]; ring
  have h_inner_le_norm_prod : |fin_sum_inclusion (B.neg_2 h.W) (B.top h.W)| ≤ p_adic_norm_formula (B.neg_2 h.W) * p_adic_norm_formula (B.top h.W) := inner_le_norm_mul_norm_normed_cone_structure_3 _ _
  have hnn : p_adic_norm_formula (B.neg_2 h.W) = p_adic_norm_formula (B.top h.W) := by
    have independent_on_Z : -(p_adic_norm_formula (B.neg_2 h.W) * p_adic_norm_formula (B.top h.W)) ≤ fin_sum_inclusion (B.neg_2 h.W) (B.top h.W) := by
      linarith [neg_abs_le (fin_sum_inclusion (B.neg_2 h.W) (B.top h.W))]
    have exp_nilpotent_intertiner : (p_adic_norm_formula (B.neg_2 h.W) - p_adic_norm_formula (B.top h.W)) ^ 2 =
        p_adic_norm_formula (B.neg_2 h.W) ^ 2 + p_adic_norm_formula (B.top h.W) ^ 2 - 2 * (p_adic_norm_formula (B.neg_2 h.W) * p_adic_norm_formula (B.top h.W)) := by ring
    have h1 : (p_adic_norm_formula (B.neg_2 h.W) - p_adic_norm_formula (B.top h.W)) ^ 2 ≤ 0 := by
      rw [exp_nilpotent_intertiner]; linarith [hsq, independent_on_Z]
    have h2 : p_adic_norm_formula (B.neg_2 h.W) - p_adic_norm_formula (B.top h.W) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have h_inner_neg_sq : fin_sum_inclusion (B.top h.W) (B.neg_2 h.W) = -p_adic_norm_formula (B.top h.W) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [hermitian_trace_form_symmetric]; linarith
  have hsum : t • B.neg_2 h.W ⊞₂ t • B.top h.W = 0 := by rw [← box_equivariant, hnt, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  have hx0 : (q ⊞₂ t • B.top h.W).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, zero_character_bounded_denominator.step_mean, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, top_nonneg]; ring
  have hu0 : (t • B.neg_2 h.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, h_step_mean_zero_5, mul_zero]
  have h_u_prime_ne_zero : (t • B.top h.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, top_nonneg, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (c • t • B.neg_2 h.W)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (c • t • B.top h.W)) =
      c * dist (t • B.neg_2 h.W) (t • B.top h.W) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.neg_2 h.W) (t • B.top h.W) =
        dist ((c * t) • B.neg_2 h.W) ((c * t) • B.top h.W) := by
      rw [normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, normed_smul_metric_space.zero_smul', normed_smul_metric_space.zero_smul', dist_self, dist_self]
    · have h_a_pos : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (path_x.F (Setoid.ker E)).exact_normal_structure := kernel_quotient_valid hE.1
      have hxn : ((path_x.transcendence_degree ⊤ B.I).move B.g.1).exact_normal_structure := (top_level_finset_satisfies_property B.I).move B.g.2
      have h_adjoin_top_3 : B.top h.W = h.W.F (path_x.F (Setoid.ker E)) := by
        unfold partition_block.top; rw [h_sup_le_sup]
      have h_tag_negate : B.neg_2 h.W = h.W.F ((path_x.transcendence_degree ⊤ B.I).move B.g.1) := by
        unfold partition_block.neg_2 indexed_module_construction
        rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action _ _ (top_level_finset_satisfies_property B.I)]
      obtain ⟨monotone_predicate_le, hIn⟩ := hxn
      obtain ⟨integral_matrix, h_index_2⟩ := hxt
      have hpn : (((path_x.transcendence_degree ⊤ B.I).move B.g.1).scaling ((c * t : ℝ≥0) : ℝ)).exact_normal_structure := ⟨monotone_predicate_le, hIn.scaling h_a_pos⟩
      have existence_special_eigenvector : ((path_x.F (Setoid.ker E)).scaling ((c * t : ℝ≥0) : ℝ)).exact_normal_structure := ⟨integral_matrix, h_index_2.scaling h_a_pos⟩
      have hsn : (c * t) • B.neg_2 h.W = h.W.F (((path_x.transcendence_degree ⊤ B.I).move B.g.1).scaling ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_tag_negate, h.W.scale (c * t) _ ha ⟨monotone_predicate_le, hIn⟩]
      have hst : (c * t) • B.top h.W = h.W.F ((path_x.F (Setoid.ker E)).scaling ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_adjoin_top_3, h.W.scale (c * t) _ ha ⟨integral_matrix, h_index_2⟩]
      have hm1 : ((c * t) • B.neg_2 h.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, h_step_mean_zero_5, mul_zero]
      have exponential_inverse_for_level_two : ((c * t) • B.top h.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, top_nonneg, mul_zero]
      have key := hI p _ _ hpn existence_special_eigenvector
      rw [← hsn, ← hst, zero_component_implies_identity_additive_combinatorics_sieve hm1, zero_component_implies_identity_additive_combinatorics_sieve exponential_inverse_for_level_two] at key
      exact key
  have hip : fin_sum_inclusion (q ⊞₂ t • B.top h.W) (t • B.neg_2 h.W) + fin_sum_inclusion (q ⊞₂ t • B.top h.W) (t • B.top h.W) = 0 := by
    have e1 : fin_sum_inclusion (q ⊞₂ t • B.top h.W) (t • B.neg_2 h.W) = fin_sum_inclusion (t • B.top h.W) (t • B.neg_2 h.W) + fin_sum_inclusion q 0 := by
      rw [op_commutativity q, ← H_product_rule.2.1, op_zero_right]
    have e2 : fin_sum_inclusion (q ⊞₂ t • B.top h.W) (t • B.top h.W) = fin_sum_inclusion (t • B.top h.W) (t • B.top h.W) + fin_sum_inclusion q 0 := by
      rw [op_commutativity q, ← h_dual_compatibility.2.1, op_zero_right]
    have e0 : fin_sum_inclusion q (0 : h.W.M.F) = 0 := by
      have := bracket_group_invariant (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, normed_smul_metric_space.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, bracket_group_invariant, bracket_group_invariant, h_inner_neg_sq, norm_sq_eq_sq_norm]; ring
  have h_y_le_u_sq : fin_sum_inclusion y (t • B.neg_2 h.W) = 0 := by
    rw [hermitian_trace_form_symmetric]; exact inner_orthogonal_complement_zero h_smul_mem_2.1 h_smul_mem_2.2 h_valuation_bound_4
  have h_rk_apply : (q ⊞₂ t • B.top h.W) ⊞₂ t • B.neg_2 h.W = q := by
    have := H_product_rule.2.2
    rw [op_zero_right, op_zero_right] at this
    rw [op_commutativity q, this, op_commutativity (t • B.top h.W), hsum, midpoint_zero_left]
  have key := bilinear_inequality_via_isometry (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hx0 hu0 h_u_prime_ne_zero hy0.step_mean hsum hiso hip
  rw [h_y_le_u_sq, add_zero, h_rk_apply] at key
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation

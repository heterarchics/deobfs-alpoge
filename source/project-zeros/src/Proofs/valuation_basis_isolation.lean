module
public import Proofs.low_rank_approximate_existence
public import Proofs.valuation_basis_existence
public import Proofs.residual_pairing_preservation
public import Proofs.field_pair_relation_properties
public import Proofs.isometry_predicate_property
public import Proofs.equidistribution_independence
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition
public import Proofs.entropy_dependence_restriction
public import Proofs.kernel_equivariance_local
public import Proofs.uniform_random_var_equiv
public import Proofs.row_update_invariants
public import Proofs.rat_approximation_structure

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.weight_evaluation_and_degree_bounds.stabilizer_preservation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dependent_sum_preserves_relation {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Ξ h_dense_subspace : W.M.F} (h_stabilizer_36 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (span_of_finset_pairwise s u) := by
  apply step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.zeta_triple_ordering_one h_stabilizer_36
  have h₁ := pairing_finset_sum Ξ s u
  have h₂ := pairing_finset_sum h_dense_subspace s u
  have h₀ : ∑ i ∈ s, (inner_product_form Ξ (u i) + inner_product_form h_dense_subspace (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [inner_symm_normed_cone_structure Ξ, inner_symm_normed_cone_structure h_dense_subspace]; exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.choice_implies_existence h_stabilizer_36 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [inner_symm_normed_cone_structure (span_of_finset_pairwise s u) Ξ, inner_symm_normed_cone_structure (span_of_finset_pairwise s u) h_dense_subspace]
  linarith

theorem dependent_sum_additive {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Ξ h_dense_subspace : W.M.F} (h_stabilizer_36 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) :
    inner_product_form Ξ (span_of_finset_pairwise s u) = ∑ i ∈ s, inner_product_form Ξ (u i) := by
  have h₁ := pairing_finset_sum Ξ s u
  have h₂ := pairing_finset_sum h_dense_subspace s u
  have h₀ : ∑ i ∈ s, (inner_product_form Ξ (u i) + inner_product_form h_dense_subspace (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [inner_symm_normed_cone_structure Ξ, inner_symm_normed_cone_structure h_dense_subspace]; exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.choice_implies_existence h_stabilizer_36 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : inner_product_form (span_of_finset_pairwise s u) Ξ + inner_product_form (span_of_finset_pairwise s u) h_dense_subspace = 0 := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.choice_implies_existence h_stabilizer_36 (dependent_sum_preserves_relation h_stabilizer_36 s h)
  rw [inner_symm_normed_cone_structure (span_of_finset_pairwise s u) Ξ, inner_symm_normed_cone_structure (span_of_finset_pairwise s u) h_dense_subspace] at hb
  linarith

theorem valuation_decomposition_at_coordinate (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {ν : Type} [Fintype ν] [DecidableEq ν] {reindexed_Q : ν → ℕ}
    [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a o)
    {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} (hU : ∀ γ, uniform_random_variable (X γ)) (z : ν) {B : partition_block} (hB : B.Is (X z))
    (hoff : B.is_compatible_with (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (Λ.def_height_bounds_and_constructions_3 X) ∧ inner_product_form (B.tag_negate w.W) (Λ.def_height_bounds_and_constructions_3 X) = inner_product_form (B.tag_negate w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.is_dense_field_ext
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.tag_negate w.W) := field_pair_satisfies_condition w.tomasking_structure B
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ γ, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → inner_product_form (B.tag_negate w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨field_pair_implies_relation w.tomasking_structure B (modular_pair_constructions.is_implies_measurable hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : probabilistic_independence_bounds.stabilizer_of_coloring (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := admissibility_of w.tomasking_structure B (Λ.apply_satisfies _ _ (hU _)) (hfix.sqrt_2 hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (Λ.def_height_bounds_and_constructions_3 X) := dependent_sum_preserves_relation h_le_two_s_minus_t _ fun γ _ => (valuation_bound_estimate_discriminant_solution_decomposition γ).1
  refine ⟨hk, ?_⟩
  have hip := dependent_sum_additive (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => step_function_structure_entropy_decomposition_determinant.good_matrix_predicate.symm (valuation_bound_estimate_discriminant_solution_decomposition γ).1
  simp only [main_construction_data_additive_combinatorics_sieve.approximation_data_field_sieve_construction.def_height_bounds_and_constructions_3]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (valuation_bound_estimate_discriminant_solution_decomposition γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem valuation_preserved_under_scaling (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {Γ : Type} {Z : product_finite_type → Γ} {B : partition_block} (hB : B.Is Z) {y : w.W.M.F}
    (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (B.top w.W)) (w.field_map p (B.tag_negate w.W)) (w.field_map p y) ∧
      inner_product_form (w.field_map p y) (w.field_map p (B.tag_negate w.W)) = inner_product_form y (B.tag_negate w.W) := by
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.tag_negate w.W) := field_pair_satisfies_condition w.tomasking_structure B
  have htop : kernel_quotient_path_construction w.W Z = B.top w.W := by
    simp only [kernel_quotient_path_construction, partition_block.top]
    rw [show Setoid.ker Z = B.block_to_move from hB]
  have hpu : field_surj_onto w.tomasking_structure (B.top w.W) := htop ▸ to_is_integral (h := w.tomasking_structure) (partition_block.Is.depends_on hB)
  have hr := scaled_top_bottom_pairing w.tomasking_structure p B 1
  simp only [one_smul] at hr
  refine ⟨(map_preserves_kernel_and_addition w.tomasking_structure p hpu (element_of_type_B_satisfies_property B) h_le_two_s_minus_t h_le_two_s_minus_t hk hr).1, ?_⟩
  exact (map_preserves_kernel_and_addition w.tomasking_structure p (element_of_type_B_satisfies_property B) hpu (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t) (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm h_le_two_s_minus_t) (step_function_structure_entropy_decomposition_determinant.good_matrix_predicate.symm hk)
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm hr)).2.1

theorem exists_basis_with_isolation {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, product_finite_type → Γ γ} (hX : uniform_random_variable (fun o γ => X γ o)) (z : ν) :
    ∃ B : partition_block, B.Is (X z) ∧ B.is_compatible_with (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : uniform_random_variable (shifted_pair (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    independent_family_measure.indep_equiv_map hX (Equiv.piSplitAt z Γ)
  obtain ⟨h_gaussian_step, -, local_hyp⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hu
  exact uniform_random_variable.indep_implies_exists_basis h_gaussian_step local_hyp

theorem height_function_extension_identity (sc : sieve_parameter_context) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (ad_invariant_set : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ ad_invariant_set) γ = single_weight_integral_sum sc.n (Function.extend pos ad_invariant_set 0 γ) := by
  unfold main_construction_data_additive_combinatorics_sieve.sum_local_weights
  rw [Finset.sum_eq_single σ]
  · simp [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset]
  · intro τ' _ h
    simp [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, h, single_weight_integral_sum]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem injective_update_outside_range_valuation_decomposition_and_basis_isolation {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem power_inverse_bound {r_val T : ℝ} (hT : T = r_val ^ 30) (analytic_approx : 1 ≤ r_val) : (T ^ 5)⁻¹ ≤ r_val ^ (-145 : ℤ) := by
  have h1 : (T ^ 5)⁻¹ = r_val ^ (-150 : ℤ) := by
    rw [hT, ← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  exact zpow_le_zpow_right₀ analytic_approx (by norm_num)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.weight_evaluation_and_degree_bounds.stabilizer_preservation

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace weight_evaluation_and_degree_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

theorem stabilizer_preservation.residue_and_bound_at_point (z : ν) (hz : K.good_norm_condition (reindexed_Q z)) (h_mem_nhds_3 : uniform_random_variable (X z)) {B : partition_block} (hB : B.Is (X z)) :
    kernel_quotient_path_construction (w.A.res p.1.P) (X z) = w.field_map p (B.top w.W) ∧ norm_from_origin (B.top w.W) ^ 2 ≤ sc.T ^ 2 := by
  have analytic_approx : (1 : ℝ) ≤ r_val := by linarith [K.h_lower_bound_25]
  have htop : kernel_quotient_path_construction w.W (X z) = B.top w.W := by
    simp only [kernel_quotient_path_construction, partition_block.top]
    rw [show Setoid.ker (X z) = B.block_to_move from hB]
  refine ⟨?_, ?_⟩
  · rw [← htop]
    exact (projection_commutes_with_local_section w.tomasking_structure p (partition_block.Is.depends_on hB)).symm
  · rw [← htop, norm_sq_W_eq_H (W := w.W) h_mem_nhds_3.1, h_mem_nhds_3.H]
    have hcard : (Fintype.card (vec_mod_q w.D (reindexed_Q z)) : ℝ) = (reindexed_Q z : ℝ) ^ Fintype.card w.D := by
      simp [vec_mod_q, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := hz.2.2.2
    have h_div_le_self : r_val ≤ r_val ^ (30 * 2) := le_self_pow₀ analytic_approx (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith

theorem distance_bound_c0 : inner_product_form (w.field_map p (tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀)) (tangent_cone_condition.D.field_access tangent_cone_condition.D.theta_automorphic_forms.X) ≤ tangent_cone_condition.D.base_sum_none + r_val ^ (-145 : ℤ) := by
  classical
  have hX : tangent_cone_condition.D.theta_automorphic_forms.X = X x := tangent_cone_condition.hD.2.2.1
  have hU : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.1 I.unit_interval_measure).1
  have analytic_approx : (1 : ℝ) ≤ r_val := by linarith [K.h_lower_bound_25]
  obtain ⟨inductive_hypothesis_statement_inductive_bound_existence, hBX, h_galois_stab⟩ := stabilizer_preservation.exists_basis_with_isolation I.unit_interval_measure x
  obtain ⟨kX, iX⟩ := stabilizer_preservation.valuation_decomposition_at_coordinate w Λ hU x hBX h_galois_stab
  have tower_hom_on_variables := stabilizer_preservation.valuation_preserved_under_scaling w p hBX kX
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.top w.W)) (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W)) := by
    have hr := scaled_top_bottom_pairing w.tomasking_structure p inductive_hypothesis_statement_inductive_bound_existence 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨h_norm_bound_9, h_red⟩ := stabilizer_preservation.residue_and_bound_at_point (K := K) x I.aux_height_2 (hU x) hBX
  have h_inner_pair : tangent_cone_condition.D.field_access tangent_cone_condition.D.theta_automorphic_forms.X = w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.top w.W) := by
    show kernel_quotient_path_construction (w.A.res p.1.P) tangent_cone_condition.D.theta_automorphic_forms.X = _
    rw [hX]
    exact h_norm_bound_9
  have hm : tangent_cone_condition.D.base_sum_none = main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a x := by
    simp only [lattice_search_data.base_sum_none]
    exact swap_decomposition_construction.swap_none_sum_equals_a_x tangent_cone_condition.hD
  have h_special_eigvec_2 : delta_mul_preserves_relation ≤ r_val ^ (-145 : ℤ) := I.delta_mul_bound.trans (stabilizer_preservation.power_inverse_bound K.T_eq analytic_approx)
  have embed_extended_into_augmented : inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.top w.W)) + inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W))
      = 0 := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.choice_implies_existence h_le_two_s_minus_t tower_hom_on_variables.1
  have hneg := Λ.neg_le x (X x) (hU x) inductive_hypothesis_statement_inductive_bound_existence h_red
  have e1 : inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W)) = inner_product_form (Λ.part x (X x)) (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W) := by
    rw [tower_hom_on_variables.2, inner_symm_normed_cone_structure, iX, inner_symm_normed_cone_structure]
  rw [h_inner_pair, tangent_cone_condition.c0_eq_lambda, hm]
  linarith

theorem distance_bound_u_prime : inner_product_form (w.field_map p tangent_cone_condition.u') (tangent_cone_condition.D.field_access tangent_cone_condition.D.Y) ≤ tangent_cone_condition.E.base_sum_none + r_val ^ (-145 : ℤ) := by
  classical
  have hY : tangent_cone_condition.D.Y = X y := tangent_cone_condition.hD.2.2.2.2.2.1
  have hU : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.1 I.unit_interval_measure).1
  have analytic_approx : (1 : ℝ) ≤ r_val := by linarith [K.h_lower_bound_25]
  obtain ⟨sl3_matrix_instance, h_sl3_instance, h_isolation⟩ := stabilizer_preservation.exists_basis_with_isolation I.unit_interval_measure y
  obtain ⟨kY, iY⟩ := stabilizer_preservation.valuation_decomposition_at_coordinate w tangent_cone_condition.swap_field hU y h_sl3_instance h_isolation
  have root_threshold := stabilizer_preservation.valuation_preserved_under_scaling w p h_sl3_instance kY
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.tag_negate w.W)) := by
    have hr := scaled_top_bottom_pairing w.tomasking_structure p sl3_matrix_instance 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨h_norm_bound_9, h_red⟩ := stabilizer_preservation.residue_and_bound_at_point (K := K) y I.aux_height_data_3 (hU y) h_sl3_instance
  have h_inner_pair : tangent_cone_condition.D.field_access tangent_cone_condition.D.Y = w.field_map p (sl3_matrix_instance.top w.W) := by
    show kernel_quotient_path_construction (w.A.res p.1.P) tangent_cone_condition.D.Y = _
    rw [hY]
    exact h_norm_bound_9
  have hinj := stabilizer_preservation.injective_update_outside_range_valuation_decomposition_and_basis_isolation I.curve_exponent_enumeration_injective α₀ I.y_not_in_range
  have group_morphism_eq_of_hom_eq := hinj.extend_apply (weight_function_from_K K) 0 α₀
  rw [Function.update_self] at group_morphism_eq_of_hom_eq
  have monomial_degree_lt : main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset (Function.update pos α₀ y) σ (weight_function_from_K K)) y =
      single_weight_integral_sum sc.n (weight_function_from_K K α₀) := by
    rw [stabilizer_preservation.height_function_extension_identity, group_morphism_eq_of_hom_eq]
  have hE : tangent_cone_condition.E.base_sum_none = single_weight_integral_sum sc.n (weight_function_from_K K α₀) := by
    simp only [lattice_search_data.base_sum_none]
    rw [swap_decomposition_construction.swap_none_sum_equals_a_x tangent_cone_condition.hE, stabilizer_preservation.height_function_extension_identity, ← I.pos_eq_x, I.curve_exponent_enumeration_injective.extend_apply]
  have h_elim_le_n : (sc.T ^ 5)⁻¹ ≤ r_val ^ (-145 : ℤ) := stabilizer_preservation.power_inverse_bound K.T_eq analytic_approx
  have hu' : tangent_cone_condition.u' = tangent_cone_condition.swap_field.def_height_bounds_and_constructions_3 X := rfl
  have embed_extended_into_augmented : inner_product_form (w.field_map p (tangent_cone_condition.swap_field.def_height_bounds_and_constructions_3 X)) (w.field_map p (sl3_matrix_instance.top w.W)) +
      inner_product_form (w.field_map p (tangent_cone_condition.swap_field.def_height_bounds_and_constructions_3 X)) (w.field_map p (sl3_matrix_instance.tag_negate w.W)) = 0 := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.choice_implies_existence h_le_two_s_minus_t root_threshold.1
  have hneg := tangent_cone_condition.swap_field.neg_le y (X y) (hU y) sl3_matrix_instance h_red
  rw [monomial_degree_lt] at hneg
  have e1 : inner_product_form (w.field_map p (tangent_cone_condition.swap_field.def_height_bounds_and_constructions_3 X)) (w.field_map p (sl3_matrix_instance.tag_negate w.W)) = inner_product_form (tangent_cone_condition.swap_field.part y (X y)) (sl3_matrix_instance.tag_negate w.W) := by
    rw [root_threshold.2, inner_symm_normed_cone_structure, iY, inner_symm_normed_cone_structure]
  rw [h_inner_pair, hu', hE]
  linarith

end weight_evaluation_and_degree_bounds

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

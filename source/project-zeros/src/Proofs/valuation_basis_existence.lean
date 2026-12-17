module
public import Proofs.interpolation_swap_structure
public import Proofs.low_rank_approximate_existence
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

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.valuation_decomposition_basis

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

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.valuation_decomposition_basis

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace swap_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

theorem main_existence_with_valuation_bounds_valuation_bounds_existence : ∃ B inductive_hypothesis_statement_inductive_bound_existence sl3_matrix_instance : partition_block, (B.Is fun o => (tangent_cone_condition.D.theta_automorphic_forms.X o, tangent_cone_condition.D.theta_automorphic_forms.T₀ o, tangent_cone_condition.D.Y o)) ∧ inductive_hypothesis_statement_inductive_bound_existence.Is tangent_cone_condition.D.theta_automorphic_forms.X ∧
    sl3_matrix_instance.Is tangent_cone_condition.D.Y ∧
    -r_val ^ (-145 : ℤ) ≤ inner_product_form (w.field_map p tangent_cone_condition.u') (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W)) ∧
    -(tangent_cone_condition.D.def_height_bounds_and_constructions_5 + r_val ^ (-145 : ℤ)) ≤ inner_product_form (w.field_map p (tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀)) (w.field_map p (sl3_matrix_instance.tag_negate w.W)) ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (B.top w.W)) (w.field_map p (B.tag_negate w.W)) ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.top w.W)) (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W)) ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.tag_negate w.W)) ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (sl3_matrix_instance.top w.W)) (w.field_map p (sl3_matrix_instance.tag_negate w.W)) (w.field_map p tangent_cone_condition.u') ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.top w.W)) (w.field_map p (inductive_hypothesis_statement_inductive_bound_existence.tag_negate w.W)) (w.field_map p (tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, hT₀, -, hUy, -, ha⟩ := tangent_cone_condition.hD
  have hY : tangent_cone_condition.D.Y = X y := hUy
  have hU : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.1 I.unit_interval_measure).1
  have analytic_approx : (1 : ℝ) ≤ r_val := by linarith [K.h_lower_bound_25]
  have valuation_subring_integral : (0 : ℝ) ≤ r_val := by linarith
  obtain ⟨B, hB⟩ := uniform_random_variable.exists_basis_x I.unit_interval_measure
  obtain ⟨inductive_hypothesis_statement_inductive_bound_existence, hBX, h_galois_stab⟩ := valuation_decomposition_basis.exists_basis_with_isolation I.unit_interval_measure x
  obtain ⟨sl3_matrix_instance, h_sl3_instance, h_isolation⟩ := valuation_decomposition_basis.exists_basis_with_isolation I.unit_interval_measure y
  have hBt : B.Is fun o => (tangent_cone_condition.D.theta_automorphic_forms.X o, tangent_cone_condition.D.theta_automorphic_forms.T₀ o, tangent_cone_condition.D.Y o) := by
    rw [hY, hX, hT₀]
    show Setoid.ker _ = B.block_to_move
    rw [← show Setoid.ker (fun o γ => X γ o) = B.block_to_move from hB]
    ext o o'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      have h1 : X x o = X x o' := congrArg (fun t => t.1) h
      have h2 : ∀ γ : ne_pair_subtype x y, X γ.1 o = X γ.1 o' := fun γ => congrFun (congrArg (fun t => t.2.1) h) γ
      have h3 : X y o = X y o' := congrArg (fun t => t.2.2) h
      funext γ
      by_cases hγx : γ = x
      · subst hγx; exact h1
      · by_cases gamma_fixes_y : γ = y
        · subst gamma_fixes_y; exact h3
        · exact h2 ⟨γ, hγx, gamma_fixes_y⟩
    · intro h
      rw [Prod.mk.injEq]
      refine ⟨congrFun h x, ?_⟩
      exact Prod.ext (funext fun γ => congrFun h γ.1) (congrFun h y)
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, hα⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at hα; exact I.hxy hα.symm
    · rw [Function.update_of_ne h] at hα
      exact h (I.curve_exponent_enumeration_injective (hα.trans I.pos_eq_x.symm))
  have hu' : tangent_cone_condition.u' = tangent_cone_condition.swap_field.def_height_bounds_and_constructions_3 X := rfl
  obtain ⟨h_val_decomp_3, h_val_decomp_2⟩ := valuation_decomposition_basis.valuation_decomposition_at_coordinate w tangent_cone_condition.swap_field hU x hBX h_galois_stab
  obtain ⟨h_val_decomp, -⟩ := valuation_decomposition_basis.valuation_decomposition_at_coordinate w tangent_cone_condition.swap_field hU y h_sl3_instance h_isolation
  obtain ⟨valuation_decomp, -⟩ := valuation_decomposition_basis.valuation_decomposition_at_coordinate w Λ hU x hBX h_galois_stab
  obtain ⟨h_decomp_basis, valuation_coord_exists⟩ := valuation_decomposition_basis.valuation_decomposition_at_coordinate w Λ hU y h_sl3_instance h_isolation
  have h_sieve_tower_2 := valuation_decomposition_basis.valuation_preserved_under_scaling w p hBX h_val_decomp_3
  have h_val_decomp_5 := valuation_decomposition_basis.valuation_preserved_under_scaling w p h_sl3_instance h_val_decomp
  have h_sieve_tower := valuation_decomposition_basis.valuation_preserved_under_scaling w p hBX valuation_decomp
  have h_val_decomp_4 := valuation_decomposition_basis.valuation_preserved_under_scaling w p h_sl3_instance h_decomp_basis
  have h_le_two_s_minus_t : ∀ B' : partition_block, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (B'.top w.W)) (w.field_map p (B'.tag_negate w.W)) := fun B' => by
    have hr := scaled_top_bottom_pairing w.tomasking_structure p B' 1
    simp only [one_smul] at hr
    exact hr
  have h_special_eigvec_2 : delta_mul_preserves_relation ≤ r_val ^ (-145 : ℤ) := by
    have h1 : (sc.T ^ 5)⁻¹ = r_val ^ (-150 : ℤ) := by
      rw [K.T_eq, ← pow_mul, zpow_neg]
      norm_cast
    have h2 : r_val ^ (-150 : ℤ) ≤ r_val ^ (-145 : ℤ) := zpow_le_zpow_right₀ analytic_approx (by norm_num)
    linarith [I.delta_mul_bound]
  have h_red : norm_from_origin (sl3_matrix_instance.top w.W) ^ 2 ≤ sc.T ^ 2 := by
    have htop : kernel_quotient_path_construction w.W (X y) = sl3_matrix_instance.top w.W := by
      simp only [kernel_quotient_path_construction, partition_block.top]
      rw [show Setoid.ker (X y) = sl3_matrix_instance.block_to_move from h_sl3_instance]
    rw [← htop, norm_sq_W_eq_H (W := w.W) (hU y).1, (hU y).H]
    have hcard : (Fintype.card (vec_mod_q w.D (reindexed_Q y)) : ℝ) = (reindexed_Q y : ℝ) ^ Fintype.card w.D := by
      simp [vec_mod_q, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := I.aux_height_data_3.2.2.2
    have h_div_le_self : r_val ≤ r_val ^ (30 * 2) := le_self_pow₀ analytic_approx (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith
  have map_witt_vector_eq : tangent_cone_condition.D.def_height_bounds_and_constructions_5 = main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a y := by
    simp only [lattice_search_data.def_height_bounds_and_constructions_5, main_construction_data_additive_combinatorics_sieve.sum_local_weights, ha]
    rfl
  have hx0 : tangent_cone_condition.swap_field.part x (X x) = 0 := by rw [tangent_cone_condition.field_galois_swap_zero x hxr]; rfl
  refine ⟨B, inductive_hypothesis_statement_inductive_bound_existence, sl3_matrix_instance, hBt, hX ▸ hBX, hY ▸ h_sl3_instance, ?_, ?_, h_le_two_s_minus_t B, h_le_two_s_minus_t inductive_hypothesis_statement_inductive_bound_existence, h_le_two_s_minus_t sl3_matrix_instance, ?_, ?_⟩
  · rw [hu', h_sieve_tower_2.2, inner_symm_normed_cone_structure, h_val_decomp_2, hx0, inner_zero_right_normed_cone_structure_3]
    exact neg_nonpos.2 (zpow_nonneg valuation_subring_integral _)
  · rw [tangent_cone_condition.c0_eq_lambda, h_val_decomp_4.2, inner_symm_normed_cone_structure, valuation_coord_exists, inner_symm_normed_cone_structure, map_witt_vector_eq]
    have := Λ.neg_le y (X y) (hU y) sl3_matrix_instance h_red
    linarith
  · rw [hu']; exact h_val_decomp_5.1
  · rw [tangent_cone_condition.c0_eq_lambda]; exact h_sieve_tower.1

end swap_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

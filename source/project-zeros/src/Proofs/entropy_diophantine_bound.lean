module

public import Proofs.diophantine_approximation_stability
public import Proofs.pairing_distance_bounds
public import Proofs.lattice_pairing_reduction
public import Proofs.bilinear_form_independence_2
public import Proofs.sum_preservation_bounds
public import Proofs.isometry_predicate_property
public import Proofs.uniform_random_var_equiv
public import Proofs.character_orthogonality
public import Proofs.kernel_equivariance_local
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction
public import Proofs.lattice_eval_orthogonal
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem entropy_bound_main_diophantine_approximation_main_10 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ) (s : ℝ≥0),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → Real.log (Fintype.card Γ) ≤ E.Z ^ κ → s ≤ 1 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q i)) → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → uniform_random_variable (fun ω => ((fun i => X i ω), V ω)) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X ⊞₂ kernel_quotient_path_construction E.w.W V)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X ⊞₂ s • kernel_quotient_path_construction E.w.W V)) ≤
        ∑ i, automorphism_family_weight m (c i) + s * Real.log (Fintype.card Γ) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hmono⟩ := pairing_bound_by_sum_of_terms (L := L) κ k
  refine ⟨k', c, ?_⟩
  intro E hE ι _ _ m r b c' q _ X Γ _ V s hι hr h_intro_var_29 _hs hb hc chi_exists depth_bound_hypothesis htop hU
  classical
  set e7_ex_transfer_map : product_finite_type → ∀ i, vec_mod_q E.w.D (q i) := fun o i => X i o with fderiv_input
  set A := E.product_construction_diophantine_approximation_main_10 b q X with hA
  set C := E.product_construction_diophantine_approximation_main_10 c' q X with hC
  set F := kernel_quotient_path_construction E.w.W V with hF
  have left_kernel_of_one_minus_eps : E.family_independence X := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst hU
  have log_bound_8 := hmono E hE m r b c' q X hι hr hb hc chi_exists depth_bound_hypothesis htop left_kernel_of_one_minus_eps
  have prime_lift := entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.pairwise_indep_symm hU
  have h_ae_linear := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.indep_2 hU
  have loc_of_v : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc V := (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd hU).1
  have h_not_in_ideal_3 : ∀ i, uniform_random_variable (X i) := fun i => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X)).1 left_kernel_of_one_minus_eps).1 i
  have h_main_2 : ∀ {a : bounded_measurable_function L} {qq : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m a qq → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf.2.2.2.1⟩
  have valuation_ring_prop : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring e7_ex_transfer_map A := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (h_main_2 (hb i)) (hb i).2.2.2.2 (h_not_in_ideal_3 i)).mono (fun o o' h => congrFun h i)
  have h_fixed_point_2 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring e7_ex_transfer_map C := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (h_main_2 (hc i)) (hc i).2.2.2.2 (h_not_in_ideal_3 i)).mono (fun o o' h => congrFun h i)
  have h_norm_convergence : is_nonpositive_on_special_set A := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun i _ =>
    E.ℛ.apply_satisfies (X i) (h_main_2 (hb i)) (hb i).2.2.2.2 (h_not_in_ideal_3 i)
  have h_n_ne_zero_2 : is_nonpositive_on_special_set C := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun i _ =>
    E.ℛ.apply_satisfies (X i) (h_main_2 (hc i)) (hc i).2.2.2.2 (h_not_in_ideal_3 i)
  have stabilizer_fixed_point_4 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring V F := entropy_decomposition_determinant.probabilistic_independence_bounds.W_Z_satisfies_predicate loc_of_v
  have surj_onto_result : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure F := additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral loc_of_v
  have h_rank_function : is_nonpositive_on_special_set F := surj_onto_result.apply_satisfies
  have h_field_surj_5 : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure (s • F) := surj_onto_result.smul s
  obtain ⟨u1, hu1, h_eq_image, exists_g_scaling, n_def⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) prime_lift (1 : ℝ≥0)
  obtain ⟨primrec_snd_unpair, hu2, surj_witness_3, h_scaling_functional, h_scaling_func_2⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) prime_lift s
  simp only [one_smul] at h_eq_image exists_g_scaling n_def
  have h_orthogonal_3 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F u1 A := n_def A h_norm_convergence valuation_ring_prop
  have orthogonal_levels_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F u1 C := n_def C h_n_ne_zero_2 h_fixed_point_2
  have h_orthogonal_smul : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F u1 (s • F) := h_eq_image.mirror_smul_x h_eq_image.mirror_point_n s
  have h_orthogonal_levels_3 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (s • F) primrec_snd_unpair A := h_scaling_func_2 A h_norm_convergence valuation_ring_prop
  have orthogonal_all_levels_4 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (s • F) primrec_snd_unpair C := h_scaling_func_2 C h_n_ne_zero_2 h_fixed_point_2
  have orthogonality_all_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (s • F) primrec_snd_unpair F := h_scaling_functional F stabilizer_fixed_point_4
  have frobenius_preserves := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition E.S surj_onto_result hu1 h_eq_image h_orthogonal_3
  have frobenius_preserves_5 := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition E.S surj_onto_result hu1 h_eq_image orthogonal_levels_2
  have h_frobenius_preserves_3 := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition E.S surj_onto_result hu1 h_eq_image h_orthogonal_smul
  have frobenius_preserves_2 := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition E.S h_field_surj_5 hu2 surj_witness_3 h_orthogonal_levels_3
  have h_frobenius_preserves_2 := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition E.S h_field_surj_5 hu2 surj_witness_3 orthogonal_all_levels_4
  have frobenius_preserves_3 := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition E.S h_field_surj_5 hu2 surj_witness_3 orthogonality_all_levels
  have h_comap_over := spectral_character_approximation.dense_embedding_data.map_preserves_pairing_lattice_pairing_reduction E.S surj_onto_result hu1 h_eq_image
  have h_extra_hypothesis := spectral_character_approximation.dense_embedding_data.map_preserves_pairing_lattice_pairing_reduction E.S h_field_surj_5 hu2 surj_witness_3
  have hz : ∀ {Y : E.w.W.M.F}, entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring e7_ex_transfer_map Y → is_nonpositive_on_special_set Y → inner_product_form Y F = 0 := by
    intro Y hY trace_zero_x
    have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.bilinear_form_additivity_bilinear_form_properties E.w.tomasking_structure h_ae_linear (a := Y) (a' := 0) (b := 0) (b' := F)
      ⟨hY, trace_zero_x⟩ (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure e7_ex_transfer_map)
      (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure V) ⟨stabilizer_fixed_point_4, h_rank_function⟩
    simpa using h2
  have hH : norm_from_origin F ^ 2 = Real.log (Fintype.card Γ) := by
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.norm_sq_W_eq_H loc_of_v, entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.H (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd hU)]
  have combined_param : inner_product_form (E.S.residual_map C) (E.S.residual_map F) = 0 := by rw [frobenius_preserves_5.2.1]; exact hz h_fixed_point_2 h_n_ne_zero_2
  have tower_height_base : inner_product_form (E.S.residual_map A) (E.S.residual_map (s • F)) = 0 := by
    rw [frobenius_preserves_2.2.1, normed_smul_metric_space.inner_smul_right_normed_cone_structure, hz valuation_ring_prop h_norm_convergence, mul_zero]
  have sigma_embedding_s_component : inner_product_form (E.S.residual_map F) (E.S.residual_map (s • F)) = s * Real.log (Fintype.card Γ) := by
    rw [frobenius_preserves_3.2.1, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.norm_sq_eq_sq_norm, hH]
  have e1 : inner_product_form (E.S.residual_map A ⊞₂ E.S.residual_map F) (E.S.residual_map C ⊞₂ E.S.residual_map (s • F)) =
      inner_product_form (E.S.residual_map A ⊞₂ E.S.residual_map F) (E.S.residual_map C) + inner_product_form (E.S.residual_map A ⊞₂ E.S.residual_map F) (E.S.residual_map (s • F)) :=
    h_extra_hypothesis.additive_pairing h_frobenius_preserves_2.1 (h_extra_hypothesis.between_add_closed frobenius_preserves_2.1 frobenius_preserves_3.1)
  have e2 : inner_product_form (E.S.residual_map C) (E.S.residual_map A ⊞₂ E.S.residual_map F) = inner_product_form (E.S.residual_map C) (E.S.residual_map A) + inner_product_form (E.S.residual_map C) (E.S.residual_map F) :=
    h_comap_over.additive_pairing frobenius_preserves.1 frobenius_preserves_5.1
  have eval_rename_sum_inr_eq_aeval_map : inner_product_form (E.S.residual_map (s • F)) (E.S.residual_map A ⊞₂ E.S.residual_map F) =
      inner_product_form (E.S.residual_map (s • F)) (E.S.residual_map A) + inner_product_form (E.S.residual_map (s • F)) (E.S.residual_map F) :=
    h_comap_over.additive_pairing frobenius_preserves.1 h_frobenius_preserves_3.1
  rw [frobenius_preserves.2.2, h_frobenius_preserves_2.2.2, e1, normed_smul_metric_space.inner_symm_normed_cone_structure (E.S.residual_map A ⊞₂ E.S.residual_map F) (E.S.residual_map C), e2,
    normed_smul_metric_space.inner_symm_normed_cone_structure (E.S.residual_map A ⊞₂ E.S.residual_map F) (E.S.residual_map (s • F)), eval_rename_sum_inr_eq_aeval_map, normed_smul_metric_space.inner_symm_normed_cone_structure (E.S.residual_map C) (E.S.residual_map A),
    normed_smul_metric_space.inner_symm_normed_cone_structure (E.S.residual_map (s • F)) (E.S.residual_map A), normed_smul_metric_space.inner_symm_normed_cone_structure (E.S.residual_map (s • F)) (E.S.residual_map F), combined_param, tower_height_base, sigma_embedding_s_component]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end

module

public import Proofs.diophantine_approximation_stability
public import Proofs.zmod_crt_surjectivity
public import Proofs.pairing_divisor_approximation
public import Proofs.lattice_pairing_reduction
public import Proofs.bilinear_form_independence_2
public import Proofs.field_independence_counting
public import Proofs.isometry_predicate_property
public import Proofs.uniform_random_var_equiv
public import Proofs.character_orthogonality
public import Proofs.convex_cone_partial_sums
public import Proofs.kernel_equivariance_local
public import Proofs.independent_family_props
public import Proofs.lattice_eval_orthogonal
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.lattice_point_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_error_bound_lattice_point_approximation_bounds : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : bounded_measurable_function L) (b : ι → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (H : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      |inner_product_form (E.S.field_access X) (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂
        E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) - automorphism_family_weight m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, k + 2, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T _hι _hr hasFDeriv_re_of_hasDerivAt _hs h_deriv hf₀ _hf₁ hf₁ hfb _hr₀ fdiff_deriv intro_hyp_2 intro_hypothesis_9 h_aux_14 hU
  classical
  have threshold_bound_indexing_construction := crt_uniqueness_and_surjectivity.surjectivity_preservation E r e X Y H T hasFDeriv_re_of_hasDerivAt hU
  set W := E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X with hW
  set A₁ := E.ℛ.sieve_map_definition s₁ _ W with hA₁
  set A₀ := E.ℛ.sieve_map_definition s₀ _ X with hA₀
  set A₂ := E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T with hA₂
  set F := kernel_quotient_path_construction E.w.W X with hF
  have h_x_le_u : uniform_random_variable X := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst threshold_bound_indexing_construction
  have hVU := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd threshold_bound_indexing_construction
  have hWU : uniform_random_variable W := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E' := fun ω z => T z ω) hVU
  have hTU : uniform_random_variable (fun ω z => T z ω) := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd (E := W) hVU
  have hTi : ∀ z, uniform_random_variable (T z) := fun z => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := T)).1 hTU).1 z
  have h_main_2 : ∀ {a : bounded_measurable_function L} {qq : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m a qq → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf.2.2.2.1⟩
  have stabilizer_fixed_pt_6 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring X A₀ := E.ℛ.fix X (h_main_2 hf₀) hf₀.2.2.2.2 h_x_le_u
  have hN₀ : is_nonpositive_on_special_set A₀ := E.ℛ.apply_satisfies X (h_main_2 hf₀) hf₀.2.2.2.2 h_x_le_u
  have h_fixed : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (fun ω => (W ω, fun z => T z ω)) A₁ :=
    (E.ℛ.fix W (h_main_2 hf₁) hf₁.2.2.2.2 hWU).mono (fun o o' h => congrArg Prod.fst h)
  have hN₁ : is_nonpositive_on_special_set A₁ := E.ℛ.apply_satisfies W (h_main_2 hf₁) hf₁.2.2.2.2 hWU
  have h_fixed_result : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (fun ω => (W ω, fun z => T z ω)) A₂ :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.measurable_product_map E.w _ fun i _ =>
      (E.ℛ.fix (T i) (h_main_2 (hfb i)) (hfb i).2.2.2.2 (hTi i)).mono
        (fun o o' h => congrFun (congrArg Prod.snd h) i)
  have hN₂ : is_nonpositive_on_special_set A₂ := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.independent_sum_preserves_condition E.w _ fun i _ =>
    E.ℛ.apply_satisfies (T i) (h_main_2 (hfb i)) (hfb i).2.2.2.2 (hTi i)
  have h_loc_x : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc X := h_x_le_u.1
  have stabilizer_fixed_point_4 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring X F := entropy_decomposition_determinant.probabilistic_independence_bounds.W_Z_satisfies_predicate h_loc_x
  have surj_onto_result : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure F := additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral h_loc_x
  have h_rank_function : is_nonpositive_on_special_set F := surj_onto_result.apply_satisfies
  obtain ⟨u₁, hu₁, ho₁, k_le_x_pow_nine, gen_ratio_in_v⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) threshold_bound_indexing_construction (1 : ℝ≥0)
  simp only [one_smul] at ho₁ k_le_x_pow_nine gen_ratio_in_v
  have hK₀ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F u₁ A₀ := k_le_x_pow_nine A₀ stabilizer_fixed_pt_6
  have hK₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F u₁ A₁ := gen_ratio_in_v A₁ hN₁ h_fixed
  have hK₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F u₁ A₂ := gen_ratio_in_v A₂ hN₂ h_fixed_result
  have orthogonality_all_levels_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F u₁ (A₁ ⊞₂ A₀) := ho₁.between_add_closed hK₁ hK₀
  have h_orthogonal_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F u₁ (A₁ ⊞₂ A₀ ⊞₂ A₂) := ho₁.between_add_closed orthogonality_all_levels_2 hK₂
  have R := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition E.S surj_onto_result hu₁ ho₁ h_orthogonal_levels
  have h_ae_linear := (entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.indep_2 threshold_bound_indexing_construction).symm
  have hz : ∀ {y : E.w.W.M.F}, entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (fun ω => (W ω, fun z => T z ω)) y → is_nonpositive_on_special_set y → inner_product_form y F = 0 := by
    intro y hy h_13
    have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.bilinear_form_additivity_bilinear_form_properties E.w.tomasking_structure h_ae_linear (a := y) (a' := 0) (b := 0) (b' := F)
      ⟨hy, h_13⟩ (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure _) (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure X)
      ⟨stabilizer_fixed_point_4, h_rank_function⟩
    simpa using h2
  have key : inner_product_form (E.S.field_access X) (E.S.residual_map (A₁ ⊞₂ A₀ ⊞₂ A₂)) = inner_product_form A₀ F := by
    change inner_product_form (E.S.residual_map F) (E.S.residual_map (A₁ ⊞₂ A₀ ⊞₂ A₂)) = _
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (E.S.residual_map F), R.2.1, normed_smul_metric_space.inner_symm_normed_cone_structure _ F, ho₁.weight_self_box_sum orthogonality_all_levels_2 hK₂,
      ho₁.weight_self_box_sum hK₁ hK₀, normed_smul_metric_space.inner_symm_normed_cone_structure F A₁, hz h_fixed hN₁, normed_smul_metric_space.inner_symm_normed_cone_structure F A₂, hz h_fixed_result hN₂,
      normed_smul_metric_space.inner_symm_normed_cone_structure F A₀]
    ring
  have hm := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_divisor_approximation_2.bilinear_form_approximation_2 E.ℛ (by have := hE.1; omega)
    (by have := hE.1; omega) (h_main_2 hf₀) hf₀.2.2.2.2 h_x_le_u
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega : k + 2 ≠ 0)) hE.2.1
  have h_t_pos_2 : 0 < E.sc.T := by linarith
  have house_pow_le_pow_house : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hE.1
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.beta_T_bounds.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) house_pow_le_pow_house) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZT k)
  rw [key]
  exact le_trans hm hbound

end spectral_character_approximation.main_structure_spectral_character_approximation.lattice_point_approximation_bounds

end

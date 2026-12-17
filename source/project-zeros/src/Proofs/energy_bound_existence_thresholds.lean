module

public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.flat_indicator_diophantine
public import Proofs.flat_function_bounds
public import Proofs.sieve_weight_lower_bound_2
public import Proofs.index_restriction_decomposition
public import Proofs.measurable_partition_fiber
public import Proofs.bilinear_form_independence
public import Proofs.exponential_threshold_energy
public import Proofs.field_height_threshold

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.energy_and_field_height_existence_thresholds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem energy_bound_from_sigma (E : main_structure_spectral_character_approximation L) {m : ℕ} {s Λ : ℝ} (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ)
    (hA : 0 < (E.A : ℝ)) (h_sigma_exists : ∀ V j, 0 ≤ σ V j) (hσ : ∀ V j, σ V j ≤ ((m / 2 : ℕ) : ℝ) * Λ / E.P)
    (h_analytic_4 : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ E.A) (hs : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ s)
    (h_main_implication_2 : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (E.multi_pair_truncation σ (m / 2)))) :
    E.good_vector_condition_spectral_character_approximation m s (E.multi_pair_truncation σ (m / 2)) := by
  classical
  have boolean_component_weight : ∀ τ j d, ((E.multi_pair_truncation σ (m / 2) τ j d : ℝ≥0) : ℝ) =
      if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ d < m / 2 then σ (τ, j) d / (E.A : ℝ) else 0 := by
    intro τ j d
    unfold main_structure_spectral_character_approximation.multi_pair_truncation
    split_ifs with h
    · exact Real.coe_toNNReal _ (div_nonneg (h_sigma_exists _ _) hA.le)
    · rfl
  refine ⟨fun τ j d => ?_, fun τ j d hd => ?_, fun τ j d => ?_, h_main_implication_2, ?_⟩
  · rw [← NNReal.coe_le_coe, boolean_component_weight, NNReal.coe_one]
    split_ifs
    · rw [div_le_one hA]
      exact (hσ _ _).trans h_analytic_4
    · norm_num
  · unfold main_structure_spectral_character_approximation.multi_pair_truncation
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have := Nat.div_le_self m 2
    omega
  · rw [boolean_component_weight]
    split_ifs
    · rw [mul_div_cancel₀ _ hA.ne']
      exact (hσ _ _).trans hs
    · rw [mul_zero]
      exact ((h_sigma_exists (τ, j) d).trans (hσ _ _)).trans hs
  · refine ⟨fun τ j => if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) then m / 2 else 0, fun τ j => ?_,
      fun τ k μ => ?_, fun V => ?_⟩
    · dsimp only
      split_ifs
      · exact Nat.div_le_self m 2
      · exact Nat.zero_le _
    · unfold main_structure_spectral_character_approximation.weighted_step_function main_structure_spectral_character_approximation.mk_word
      dsimp only
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ k < m / 2
      · rw [if_pos (show k < (if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) then m / 2 else 0) by
          rw [if_pos ⟨hj.1, hj.2.1⟩]; exact hj.2.2)]
        have h1 : E.multi_pair_truncation σ (m / 2) τ j k ≤ 1 := by
          rw [← NNReal.coe_le_coe, boolean_component_weight, if_pos hj, NNReal.coe_one, div_le_one hA]
          exact (hσ _ _).trans h_analytic_4
        calc E.multi_pair_truncation σ (m / 2) τ j k * (E.union_of_sets_for_block j).indicator 1 μ
            ≤ 1 * (E.union_of_sets_for_block j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 bot_le
          _ = _ := one_mul _
      · have h0 : E.multi_pair_truncation σ (m / 2) τ j k = 0 := by rw [← NNReal.coe_eq_zero, boolean_component_weight, if_neg hj]
        rw [h0, zero_mul]
        exact bot_le
    · unfold main_structure_spectral_character_approximation.fiber_sum
      dsimp only
      calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = V),
            (if x.2 < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (x.1, x.2) = (x.1, x.2) then m / 2 else 0)
          ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = V),
              (if x = V then m / 2 else 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxV := (Finset.mem_filter.1 hx).2
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd (by rw [← hxV]; exact h1.2.symm) h2
            · exact Nat.zero_le _
            · exact le_refl _
        _ ≤ m / 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact Nat.zero_le _

theorem scaled_bound_preserved (E : main_structure_spectral_character_approximation L) {s : ℝ} {v : main_structure_spectral_character_approximation.weight_function_type L} (hs : 0 ≤ s)
    (boolean_component_weight : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.weighted_step_function v τ k μ : ℝ) ≤ s := by
  classical
  by_cases h : ∃ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
  · obtain ⟨j, hj, hμ⟩ := h
    have he : E.weighted_step_function v τ k μ = v τ j k := by
      unfold main_structure_spectral_character_approximation.weighted_step_function
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      · intro j' _ kernel_nonzero_2
        have hn : μ ∉ E.union_of_sets_for_block j' := fun h' => kernel_nonzero_2 (main_structure_spectral_character_approximation.main_energy_and_height_bounds.partition_weights_and_step_functions.set_index_unique E h' hμ)
        rw [Set.indicator_of_notMem hn, mul_zero]
    rw [he]
    exact boolean_component_weight τ j k
  · push_neg at h
    have he : E.weighted_step_function v τ k μ = 0 := by
      unfold main_structure_spectral_character_approximation.weighted_step_function
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Set.indicator_of_notMem (h j hj), mul_zero]
    rw [he, NNReal.coe_zero, mul_zero]
    exact hs

end spectral_character_approximation.energy_and_field_height_existence_thresholds

end

namespace spectral_character_approximation.section_distance_inequality_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem average_gap (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p : R.supp, (∀ k, (R.L' p).parameter_size_constraints_complexity_degree_bounds tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q) ∧
    ∀ b : Fin tendsto_to_zero_transverse_tendsto.I, ∃ v : main_structure_spectral_character_approximation.weight_function_type L,
      (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) v ∧
      (R.L' p).closeness_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).weighted_step_function v) ∧
      (∀ τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).weighted_step_function v τ j μ : ℝ) ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) ∧
      ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
        haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
        ((R.L' p).A : ℝ) * automorphism_family_weight tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function v) + (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) -
            tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 2 ≤
          ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
            (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
              ((R.dense_embedding p.1).base_point ((R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function v) tendsto_to_zero_transverse_tendsto.q (X k))) := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨nat_seq_to_real_seq, hI⟩ := main_structure_spectral_character_approximation.index hH 1 k'
  obtain ⟨c₁, h₁⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := energy_and_field_height_existence_thresholds.main_existence_threshold_energy_and_field_height_existence_thresholds (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := energy_and_field_height_existence_thresholds.field_height_bound_existence_energy_and_field_height_existence_thresholds hH k' β₀ A a K₀ Q cH
  refine ⟨max (max nat_seq_to_real_seq c₁) (max c₂ c₃), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ threshold_n (le_trans (by omega) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := h₂ threshold_n (le_trans (by omega) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, hx₃⟩ := h₃ threshold_n (le_trans (by omega) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun tendsto_to_zero_transverse_tendsto R hx p => ?_⟩
  have hx1 : x₁ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_x_le_shift : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨h_intro_23, h_intro_var_14, -, -, h_sieve_bound_4, -, h_domain, -, -, -, h_intro_47, -⟩ := hx₁ tendsto_to_zero_transverse_tendsto R hx1
  obtain ⟨hm1, witt_map_eq, h_poly_coeff_nonneg, h_37, hpc⟩ := hx₂ tendsto_to_zero_transverse_tendsto R hx2 p
  have intro_hypothesis : (R.L' p).valid_encoding_structure_conditional_midpoint_protocol nat_seq_to_real_seq := main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (by omega) hc) (R.valid_encoding_conditional p.1 p.2)
  have hmn : tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ (R.L' p).sc.n := by exact_mod_cast witt_map_eq.trans (R.L' p).z_le_sc_n
  have h_mul_le_mul_6 : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1),
      ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, R.S k.1 ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) ≤
        (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by
    intro b τ u
    calc _ = ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
          R.S k ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) :=
          Finset.sum_congr rfl fun i _ => (flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b
            (fun k => R.S k ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P))).symm
      _ ≤ _ := h_intro_var_14 p b τ u
  have omega1_relation : (0 : ℝ) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by positivity
  have h_deriv_ne : ∀ (k : R.irreducible_complex_representation_data) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 := by
    intro k τ j
    have h : ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j : ℝ) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 :=
      flat_function_bounds.flat_bound_by_uniform_M (h_intro_23 p (R.index_to_component k)) omega1_relation (hM (R.index_to_component k)) ⟨k, rfl⟩ τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j : ℝ) * 2 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling)
  have h_good_regime : ∀ k, (R.L' p).parameter_size_constraints_complexity_degree_bounds tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q := fun k =>
    ⟨h_mul_le_mul_6, hmn, witt_map_eq, main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds (R.L' p) (fun τ j => (h_deriv_ne k τ j).trans (Nat.div_le_self _ _)), h_sieve_bound_4⟩
  refine ⟨h_good_regime, fun b => ?_⟩
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos (by linarith [R.lower_bound_z]) _) R.sieve_height_bound
  have ha₀ : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := by
    show 0 ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x
    exact mul_nonneg hh.le (by linarith)
  have h_norm_nonzero : 0 ≤ 2 * tendsto_to_zero_transverse_tendsto.a₀ := by linarith
  have hcard : (Fintype.card {k : R.irreducible_complex_representation_data // R.index_to_component k = b} : ℝ) ≤ (R.L' p).Z ^ 1 := by
    rw [pow_one]
    exact le_trans (by exact_mod_cast Fintype.card_subtype_le _) h_intro_47
  have hdisj : ∀ k k' : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, k ≠ k' → ∀ τ j,
      (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j = 0 ∨ (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' degree_le_x τ j
    by_cases h : (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (flat_function_bounds.flat_support_separated (h_intro_23 p b) degree_le_x τ j h)
  have bound_second : ∀ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ,
      (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) x.1 x.2 ≠ 0 → (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) y.1 y.2 ≠ 0 →
        (R.L' p).galois_action_shift x = (R.L' p).galois_action_shift y → x = y :=
    fun k x y hx hy ht => main_structure_spectral_character_approximation.flat_injectivity (h_intro_23 p b) k hx hy ht
  have h_fiber_sum : ∀ V, (R.L' p).fiber_sum
      (main_structure_spectral_character_approximation.sum_family fun k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b} => (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1)) V ≤
        tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 := by
    intro V
    have h : ((R.L' p).fiber_sum
        (main_structure_spectral_character_approximation.sum_family fun k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b} => (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1)) V : ℝ) ≤
          (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := flat_function_bounds.flat_sum_bounded_by_M (h_intro_23 p b) (hM b) V
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).fiber_sum
      (main_structure_spectral_character_approximation.sum_family  fun k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b} => (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1)) V : ℝ) * 2 ≤
        tendsto_to_zero_transverse_tendsto.log_sq_ceiling)
  obtain ⟨σ, h_sigma_exists, h_sigma_le, h_main_implication_2, val_approximation, log_bound_8⟩ := hI (R.L' p) intro_hypothesis (ι := {k : R.irreducible_complex_representation_data // R.index_to_component k = b})
    (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) (fun k => (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1)) (2 * tendsto_to_zero_transverse_tendsto.a₀) hcard hm1
    (Nat.div_le_self _ _) (Nat.div_le_self _ _) witt_map_eq hmn (fun k τ j => h_deriv_ne k.1 τ j)
    (fun k τ j h => (hpc k.1 τ j h).1) hdisj bound_second h_fiber_sum (fun k τ j h => (hpc k.1 τ j h).2) h_37 h_norm_nonzero
  have hP : (0 : ℝ) < (R.L' p).P := by
    have h5 : 5 ≤ (R.L' p).P := (R.L' p).lower_bound_on_M
    exact_mod_cast (by omega : 0 < (R.L' p).P)
  have hs : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) / (R.L' p).P ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
    have h2 : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * 2 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast Nat.div_mul_le_self tendsto_to_zero_transverse_tendsto.log_sq_ceiling 2
    show _ ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ / (R.L' p).P
    rw [div_le_div_iff_of_pos_right hP]
    nlinarith
  have h_energy_bound_2 := energy_and_field_height_existence_thresholds.energy_bound_from_sigma (R.L' p) σ h_poly_coeff_nonneg h_sigma_exists h_sigma_le h_37 hs h_main_implication_2
  refine ⟨(R.L' p).multi_pair_truncation σ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2), h_energy_bound_2, val_approximation,
    energy_and_field_height_existence_thresholds.scaled_bound_preserved (R.L' p) (le_trans (le_trans (h_sigma_exists (1, 0) 0) (h_sigma_le _ _)) hs) h_energy_bound_2.2.2.1,
    fun X full_theorem_hypotheses_bundle h_encard_le => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have four_k_eq : ∀ k, uniform_random_variable (X k) := by
    have h1 : uniform_random_variable fun o k => X k o := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_encard_le).1
    exact ((indep_pi_iff (E := X)).1 h1).1
  obtain ⟨schwarz_form_and_metric_smoothness, h_log_height_nonneg_4, -⟩ := exists_independent_rename (vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (modular_update_probability.loc_const ())
  have h_step_integral_bound : (R.L' p).parameter_size_constraints_complexity_degree_bounds tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function ((R.L' p).multi_pair_truncation σ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2))) tendsto_to_zero_transverse_tendsto.q :=
    ⟨h_mul_le_mul_6, hmn, witt_map_eq, h_main_implication_2, h_sieve_bound_4⟩
  have h_size_condition : (R.L' p).size_condition_diophantine_approximation_main_10_3 tendsto_to_zero_transverse_tendsto.log_sq_ceiling (2 * (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2)) tendsto_to_zero_transverse_tendsto.q := by
    have h := ((h_domain p).1)
    refine ⟨h.1, le_trans ?_ h.2.1, h.2.2⟩
    gcongr
    · have h5 : 5 ≤ (R.L' p).P := (R.L' p).lower_bound_on_M
      exact_mod_cast (by omega : 1 ≤ (R.L' p).P)
    · exact Nat.mul_div_le tendsto_to_zero_transverse_tendsto.log_sq_ceiling 2
  have hm := log_bound_8 tendsto_to_zero_transverse_tendsto.q schwarz_form_and_metric_smoothness h_sieve_bound_4 h_size_condition (h_domain p).2.2.2 h_log_height_nonneg_4
  have hl := hx₃ tendsto_to_zero_transverse_tendsto R hx3 p b σ h_sigma_exists h_sigma_le schwarz_form_and_metric_smoothness h_log_height_nonneg_4
  have hsum : (∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
      (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
        ((R.dense_embedding p.1).base_point ((R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function ((R.L' p).multi_pair_truncation σ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2))) tendsto_to_zero_transverse_tendsto.q (X k)))) =
      ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b},
        (R.L' p).S.b ((R.L' p).ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1))) tendsto_to_zero_transverse_tendsto.q schwarz_form_and_metric_smoothness)
          ((R.L' p).S.base_point ((R.L' p).A • (R.L' p).ℛ.sieve_map_definition ((R.L' p).weighted_step_function ((R.L' p).multi_pair_truncation σ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2))) tendsto_to_zero_transverse_tendsto.q schwarz_form_and_metric_smoothness)) := by
    rw [flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact pushforward_measure (R.L' p) (h_good_regime k.1) h_step_integral_bound (R.L' p).A h_log_height_nonneg_4 (four_k_eq k.1)
  have hidx : (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) = (R.L' p).galois_averaged_triple_sum
      (main_structure_spectral_character_approximation.sum_family fun k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b} => (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1)) := by
    congr 1
    funext τ j
    exact flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b _
  rw [hidx, hsum]
  refine le_trans ?_ hm
  linarith [hl]

end spectral_character_approximation.section_distance_inequality_bounds

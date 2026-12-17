module
public import Proofs.restricted_function_eval
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.fiber_independence_option_sum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.energy_decay_and_main_inequality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_decay (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → product_finite_type → vec_mod_q E.w.D E.top, E.family_independence W →
    (∀ i, probability_x (fun ω => E.lift_to_power (2 * F.r) (W i) ω ≠ E.matrix_transformed_family (option_matrix (Fin F.M)) (2 * F.r) F.select_vector i ω) ≤
      E.sc.τ / 16) →
    ∀ (a₀ a₁ : bounded_measurable_function L) (w : Fin F.M → ℝ≥0), bounded_measurable_function.is_pull_family E.g F.m a₀ → bounded_measurable_function.is_pull_family E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a₀ F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)))
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := matrix_constrained_approximation_bound hH (κ + 1) k
  obtain ⟨c₂, h₂⟩ := existence_of_constants (L := L)
  obtain ⟨c₃, h₃⟩ := existence_of_bounds_diophantine_approximation_main_10 (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM W hW hres a₀ a₁ w ha₀ ha₁ h_threshold_bound hle₁ hw => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_max_of_le_right (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (le_max_of_le_right (le_max_right _ _))
  obtain ⟨h_good_regime, depth_bound_hypothesis, -, -⟩ := h₂ E h_prob_indep_bound_5 F
  obtain ⟨power_series_homogenized_eval, h_eventually_separated, height_one_spectrum_of_maximal, hts', h_sum_bound_15, hfm, hgm⟩ := h₃ E w_unipotent F
  have hf_result_1 : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q := h_good_regime F.y (by simp) F.q (by simp)
  have param_size_bounds_2 : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q₁ := h_good_regime F.y (by simp) F.q₁ (by simp)
  have h_total_degree_bound_2 : E.parameter_size_constraints_complexity_degree_bounds F.m F.c E.top := h_good_regime F.c (by simp) E.top (by simp)
  let a : Option (Fin F.M) → bounded_measurable_function L := fun i => i.elim a₀ fun _ => a₁
  let cc : Option (Fin F.M) → bounded_measurable_function L := fun i => i.elim 0 fun j => w j • F.c
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ i, E.parameter_size_constraints_complexity_degree_bounds F.m (a i) (F.select_dimension i) := by
    intro i
    cases i with
    | none =>
      unfold main_structure_spectral_character_approximation.parameter_size_constraints_complexity_degree_bounds
      exact ⟨hf_result_1.1, hf_result_1.2.1, hf_result_1.2.2.1, ha₀, hf_result_1.2.2.2.2⟩
    | some _ =>
      unfold main_structure_spectral_character_approximation.parameter_size_constraints_complexity_degree_bounds
      exact ⟨param_size_bounds_2.1, param_size_bounds_2.2.1, param_size_bounds_2.2.2.1, ha₁, param_size_bounds_2.2.2.2.2⟩
  have hfc : ∀ i, E.parameter_size_constraints_complexity_degree_bounds F.m (cc i) E.top := by
    intro i
    cases i with
    | none =>
      have h0 : ((0 : ℝ≥0) • F.c) = 0 := zero_smul _ _
      have hon : bounded_measurable_function.is_pull_family E.g F.m (0 : bounded_measurable_function L) := h0 ▸ scaling_preservation_diophantine_approximation_main_10 h_total_degree_bound_2.2.2.2.1 zero_le_one
      unfold main_structure_spectral_character_approximation.parameter_size_constraints_complexity_degree_bounds
      exact ⟨h_total_degree_bound_2.1, h_total_degree_bound_2.2.1, h_total_degree_bound_2.2.2.1, hon, h_total_degree_bound_2.2.2.2.2⟩
    | some j =>
      unfold main_structure_spectral_character_approximation.parameter_size_constraints_complexity_degree_bounds
      exact ⟨h_total_degree_bound_2.1, h_total_degree_bound_2.2.1, h_total_degree_bound_2.2.2.1, scaling_preservation_diophantine_approximation_main_10 h_total_degree_bound_2.2.2.2.1 (hw j), h_total_degree_bound_2.2.2.2.2⟩
  have hac : ∀ i τ j μ', a i τ j μ' ≤ E.mk_word F.decompose_F τ j μ' := by
    intro i τ j μ'
    cases i with
    | none => exact h_threshold_bound τ j μ'
    | some _ => exact hle₁ τ j μ'
  have hcc : ∀ i τ j μ', cc i τ j μ' ≤ E.mk_word F.restricted_function τ j μ' := by
    intro i τ j' μ'
    cases i with
    | none =>
      show (0 : ℝ≥0) ≤ _
      exact zero_le
    | some j =>
      show w j • F.c τ j' μ' ≤ _
      rw [smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le (hw j)).trans (power_series_homogenized_eval τ j' μ')
  have h_aux_height_data : ∀ i, E.good_norm_condition F.m (2 * F.r) (F.select_dimension i) := by
    intro i
    cases i with
    | none => exact depth_bound_hypothesis F.q (by simp)
    | some _ => exact depth_bound_hypothesis F.q₁ (by simp)
  have h_aux_height_2 : ∀ _ : Option (Fin F.M), E.good_norm_condition F.m (2 * F.r) E.top := fun _ => depth_bound_hypothesis E.top (by simp)
  have left_kernel_of_one_minus_eps : E.family_independence F.select_vector := (vector_properties F).2.2.2
  have hcard : (Fintype.card (Option (Fin F.M)) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_option, Fintype.card_fin, pow_succ]
    have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
    have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_m_plus_one
    have h_le_self_pow_2 : (0 : ℝ) ≤ E.Z ^ κ := le_trans (by positivity) hM
    have := mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds h_le_self_pow_2
    push_cast
    linarith
  have hX' := indep_pi_iff.1 left_kernel_of_one_minus_eps
  have hxo : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a i) (F.select_dimension i) (F.select_vector i)) ∧ stabilizer_of_coloring (F.select_vector i) (E.ℛ.sieve_map_definition (a i) (F.select_dimension i) (F.select_vector i)) := by
    intro i
    have hT : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (a i) :=
      ⟨(bilinear_form_add_left_pointwise_product_bilinear_shift i).1, (bilinear_form_add_left_pointwise_product_bilinear_shift i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (bilinear_form_add_left_pointwise_product_bilinear_shift i).2.2.2.1⟩
    exact ⟨E.ℛ.apply_satisfies (F.select_vector i) hT (bilinear_form_add_left_pointwise_product_bilinear_shift i).2.2.2.2 (hX'.1 i), E.ℛ.fix (F.select_vector i) hT (bilinear_form_add_left_pointwise_product_bilinear_shift i).2.2.2.2 (hX'.1 i)⟩
  have hsum : E.product_construction_diophantine_approximation_main_10 a F.select_dimension F.select_vector =
      E.ℛ.sieve_map_definition a₀ F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k) :=
    option_indexed_independence_and_orthogonality.option_indexed_sum_decomposition left_kernel_of_one_minus_eps (fun i => E.ℛ.sieve_map_definition (a i) (F.select_dimension i) (F.select_vector i)) (fun i => (hxo i).1)
      (fun i => (hxo i).2)
  have key := h₁ E h_approx_condition F.m (2 * F.r) F.decompose_F F.restricted_function a cc (option_matrix (Fin F.M)) F.select_dimension (fun _ => E.top) F.select_vector W
    (Or.inr rfl) hcard F.m_ge_one F.m_le_z F.m_le_n hfm hgm h_eventually_separated h_sum_bound_15 height_one_spectrum_of_maximal hts' bilinear_form_add_left_pointwise_product_bilinear_shift hfc hac hcc h_aux_height_data h_aux_height_2
    left_kernel_of_one_minus_eps hW hres
  rw [hsum] at key
  exact key

end spectral_character_approximation.main_structure_spectral_character_approximation.energy_decay_and_main_inequality

end

module

public import Proofs.iterated_sequence_build
public import Proofs.galois_field_decomposition
public import Proofs.vertex_decomposition_bound
public import Proofs.approximation_bound_vertex
public import Proofs.energy_shift_stability
public import Proofs.reduction_distance_bounds
public import Proofs.energy_residual_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_error_bound_main_approximation_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → quotient_valid_sections L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : product_finite_type → vec_mod_q E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ → f a τ i ≠ 0 →
      is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ i (f a τ i))) q X)
          (E.S.base_point (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.single_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F
            (E.galois_action_shift (τ, i)))) q X)) ≤
        E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ i (f a τ i))) q X)
          (E.S.base_point (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F)) q X)) +
          E.g.β * (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := vertex_modification_approximation_bound.main_approximation_bound_vertex_modification_approximation_bound hH (2 * k + 6)
  obtain ⟨c₂, h₂⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  refine ⟨max (max c₁ c₂) (2 * k + 9), fun E hE ι _ _ f n m F Λ q _ X a τ i hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4 h_domain h_upsilon_sq_bound hX => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol (2 * k + 9) := hE.mono (le_max_right _ _)
  obtain ⟨hsplit, h_height_bound_17, h_ring, h_analytic_4, h_nested_poly_bounded, -⟩ := vertex_modification_approximation_bound.decomposition_bound_and_divisibility E hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4
  have h_main_2 : ∀ {b : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m b q → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  have hcR : 2 * k + 9 ≤ E.nat_matrix_to_real := w_unipotent.1
  have h_one_le_entry : 1 ≤ E.nat_matrix_to_real := by omega
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega : 2 * k + 9 ≠ 0)).trans w_unipotent.2.1
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := jac_det_field.trans hZT
  have valuation_subring_integral : 0 < E.sc.T := by linarith
  have h_eps_bound_8 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (2 * k + 6))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have h1 : (E.sc.T ^ E.nat_matrix_to_real)⁻¹ ≤ (E.sc.T ^ (2 * k + 8))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))
    have h2 : (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (2 * k + 6))⁻¹ := by
      rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add]
      field_simp
    have h3 : (E.sc.T ^ (2 * k + 6))⁻¹ ≤ (E.Z ^ (2 * k + 6))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h_z_nonneg.le hZT _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := h2
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := h3
  have hβ : E.Z ^ (2 * k + 6) ≤ E.g.β := by
    have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
    calc E.Z ^ (2 * k + 6) ≤ E.sc.T ^ (2 * k + 6) := pow_le_pow_left₀ h_z_nonneg.le hZT _
      _ ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx (by omega)
      _ ≤ E.g.β := h_bound_122
  have hw := (E.ℛ.apply_satisfies X (h_main_2 h_nested_poly_bounded) h_sieve_bound_4 hX).step_mean
  have hu := (E.ℛ.apply_satisfies X (h_main_2 h_height_bound_17) h_sieve_bound_4 hX).step_mean
  have boolean_component_weight := (E.ℛ.apply_satisfies X (h_main_2 h_ring) h_sieve_bound_4 hX).step_mean
  have hu' := (E.ℛ.apply_satisfies X (h_main_2 h_analytic_4) h_sieve_bound_4 hX).step_mean
  have h_red : ∀ {b : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m b q → norm_from_origin (E.ℛ.sieve_map_definition b q X) ≤ E.Z := by
    intro b hb
    have h := h₂ E h_prob_indep_bound_5 m q b X hb hX
    have h0 := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (E.ℛ.sieve_map_definition b q X)
    nlinarith
  have h_main_bound_3 := h₁ E h_approx_condition f n m F Λ q X a τ i hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4 h_domain hX
  have huv := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairwise_height_lower_bound E.ℛ h_one_le_entry (h_main_2 h_height_bound_17) (h_main_2 h_ring) h_sieve_bound_4 h_sieve_bound_4 hX hX
  have hwv := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairwise_height_lower_bound E.ℛ h_one_le_entry (h_main_2 h_nested_poly_bounded) (h_main_2 h_ring) h_sieve_bound_4 h_sieve_bound_4 hX hX
  have hdist : dist (E.ℛ.sieve_map_definition (E.weighted_step_function (E.single_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F
      (E.galois_action_shift (τ, i)))) q X ⊞₂ E.ℛ.sieve_map_definition (E.weighted_step_function (vertex_modification_approximation_bound.modify_at_vertex E (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F
        (E.galois_action_shift (τ, i)))) q X) (E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F)) q X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    have hA' := h_main_2 h_analytic_4
    rw [hsplit] at hA' ⊢
    rw [dist_comm]
    exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_additivity_bound E.ℛ h_one_le_entry (h_main_2 h_height_bound_17) (h_main_2 h_ring) hA' h_sieve_bound_4 hX
  exact vertex_modification_approximation_bound.energy_shift_stability E k hw hu boolean_component_weight hu' (h_red h_nested_poly_bounded) (h_red h_ring) h_main_bound_3 huv hwv hdist h_eps_bound_8 hβ

end spectral_character_approximation.main_structure_spectral_character_approximation.main_approximation_bounds

end

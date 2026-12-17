module
public import Proofs.extended_index_valuation_weight
public import Proofs.approximation_truncation
public import Proofs.fiber_decomposition_scale
public import Proofs.part_decomposition_variance
public import Proofs.sum_quality_amplification
public import Proofs.sieve_decomposition_2
public import Proofs.cardinality_bound_config

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_large_threshold (hH : uniform_nonempty_property L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ threshold_natural : ℕ, c₂ ≤ threshold_natural ∧ ∀ cF : ℕ, threshold_natural ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
    ∀ sc₂ : sieve_parameter_context, scaled_schedule_condition w sc sc₂ g c₂ cF →
      Nonempty (extended_tiling_structure w c sc sc₂ g σ iA exponential_map_definition S q J X V Ps) := by
  obtain ⟨cH, h_card_mul_le, h_jacket_instance⟩ := main_field_existence_main_existence_theorem hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨vec_to_int, h_extra_6⟩ := h_jacket_instance cF hcF
  obtain ⟨cS, imag_lower_bound⟩ := step_finite_decomposition.nonvanishing_coefficient_eventually (L := L)
  obtain ⟨supported_by_K_only, supported_by_k_3⟩ := step_finite_decomposition.existence_of_sieve_decomposition (L := L) cH c₂ cF
  obtain ⟨combined_param, hermitian_matrix_eq⟩ := step_finite_decomposition.double_sum_quality_existence (L := L) cH c₂
  obtain ⟨mod_Mprime_lift, h_witness_62⟩ := step_finite_decomposition.cardinality_bound_for_configuration (L := L)
  refine ⟨max (max vec_to_int cS) (max supported_by_K_only (max combined_param mod_Mprime_lift)), ?_⟩
  intro c hc w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hyp sc₂ opaque_X_property_from_group_data
  classical
  obtain ⟨sc₁, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sum_eq_5⟩ :=
    h_extra_6 c (by omega) w sc sc₂ g hyp.beta_T_bounds hyp.eta opaque_X_property_from_group_data
  have kernel_nonzero_2 := imag_lower_bound c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp
  haveI nonvanishing_period : ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, NeZero (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨kernel_nonzero_2 γ⟩
  obtain ⟨tiling_type, h_mono_product, h_total_degree_bound_3, Z, doubly_stoch_matrix_field, hu, hinl, h_sum_elim_eq, h_aeval_zero_2⟩ :=
    step_finite_decomposition.fiber_decomposition_existence w g sc.T sc.n Ps q X V hyp.unit_interval_measure
  obtain ⟨analytic_growth_bounds, h_tangent_space, h_degree_bound_5, h_tangent_extra⟩ :=
    supported_by_k_3 c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp sc₂ opaque_X_property_from_group_data sc₁ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sum_eq_5 nonvanishing_period
  have witt_vector_exists : uniform_random_variable (fun t γ => doubly_stoch_matrix_field γ t) := independent_family_measure.indep_fst h_aeval_zero_2
  have hunif : ∀ γ, uniform_random_variable (doubly_stoch_matrix_field γ) := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff.mp witt_vector_exists).1
  obtain ⟨hsplit, shimura_composite_witness, h_norm_squared_eq, -⟩ := step_finite_decomposition.approximation_data_field_sieve_construction.part_decomposition_and_variance_identity analytic_growth_bounds doubly_stoch_matrix_field witt_vector_exists
  have hfix := step_finite_decomposition.approximation_data_field_sieve_construction.part_decomposition_sum_inr analytic_growth_bounds doubly_stoch_matrix_field witt_vector_exists Z h_sum_elim_eq
  choose y hy hy' using fun x => h_tangent_extra x (doubly_stoch_matrix_field (Sum.inr x)) (hunif (Sum.inr x))
  have pure_shimura_hypothesis : (span_of_finset_pairwise Finset.univ fun i => analytic_growth_bounds.part (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i))) =
      span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ (y i) := by
    congr 1
    funext i
    exact hy i
  obtain ⟨hcard, h_second_component_3⟩ := h_witness_62 c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp
  have h_poly_exists := hermitian_matrix_eq c (by omega) w sc sc₂ g cF y hyp.beta_T_bounds opaque_X_property_from_group_data hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h4 ▸ h.2⟩)
  have box_sum_eq_product : (span_of_finset_pairwise Finset.univ fun α => analytic_growth_bounds.part (Sum.inl α) (doubly_stoch_matrix_field (Sum.inl α))) = w.product_over_indexed_galois_families J X := by
    unfold main_construction_data_additive_combinatorics_sieve.product_over_indexed_galois_families
    congr 1
    funext α
    rw [hinl α]
    exact h_tangent_space α (X α)
  have hsq : norm_from_origin (span_of_finset_pairwise Finset.univ fun i => analytic_growth_bounds.part (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [h_norm_squared_eq]
    calc ∑ i, norm_from_origin (analytic_growth_bounds.part (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i))) ^ 2
        ≤ ∑ _i : Ps × κ × Fin (2 * sc.n + 1),
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := analytic_growth_bounds.sq_norm_eq_integral_sq (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i)) (hunif (Sum.inr i))
          rwa [opaque_X_property_from_group_data.1.2.1, opaque_X_property_from_group_data.1.2.2.2.1] at this
      _ = (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 8 := h_second_component_3
      _ = (sc.T ^ 4) ^ 2 := by ring
  have cumulative_implication : 0 ≤ sc.T ^ 4 := by have := sc.sc_T_lower_bound; positivity
  refine ⟨{
    tiling_type := tiling_type
    Z := Z
    unit_interval_measure := hu
    type_e := (span_of_finset_pairwise Finset.univ fun i => analytic_growth_bounds.part (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i)))
    apply_satisfies := shimura_composite_witness
    fix := hfix
    ball_bounds := ?_
    approx := pure_shimura_hypothesis ▸ h_poly_exists
    doubly_stoch_matrix_field := doubly_stoch_matrix_field
    left_inl_eq := hinl
    f_exists := h_sum_elim_eq
    proper_action_data_4 := h_aeval_zero_2
    Λ := analytic_growth_bounds
    point_evaluation_scalar_mult := ?_
    main_inequality_estimate_main_existence_theorem := h_degree_bound_5 }⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [hsq, hlt, cumulative_implication]
  · rw [hsplit, box_sum_eq_product]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

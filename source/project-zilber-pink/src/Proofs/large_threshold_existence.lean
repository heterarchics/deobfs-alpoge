module
public import Proofs.extended_index_valuation
public import Proofs.truncation_approximation_existence
public import Proofs.scale_factor_fiber_decomp
public import Proofs.part_decomposition_variance
public import Proofs.sum_quality_amplification
public import Proofs.sieve_decomposition
public import Proofs.cardinality_bound_threshold

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_large_threshold (hH : uniform_nonempty_property L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ threshold_natural_2 : ℕ, c₂ ≤ threshold_natural_2 ∧ ∀ cF : ℕ, threshold_natural_2 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ sc₂ : sieve_parameter_context, scaled_schedule_condition w sc sc₂ g c₂ cF →
      Nonempty (extended_tiling_structure w c sc sc₂ g σ iA commuting_subalgebra_def S q J X V Ps) := by
  obtain ⟨cH, h_card_mul_le, h_jacket_instance⟩ := main_field_existence_main_existence_theorem hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨vec_to_int, h_extra_7⟩ := h_jacket_instance cF hcF
  obtain ⟨cS, imag_lower_bound⟩ := iterative_sequence_structure.nonvanishing_coefficient_eventually (L := L)
  obtain ⟨supported_by_K_only, supported_by_k_3⟩ := iterative_sequence_structure.existence_of_sieve_decomposition (L := L) cH c₂ cF
  obtain ⟨combined_param, hermitian_matrix_eq⟩ := iterative_sequence_structure.double_sum_quality_existence (L := L) cH c₂
  obtain ⟨C_map_subtype_commutes, h_witness_76⟩ := iterative_sequence_structure.cardinality_bound_for_configuration (L := L)
  refine ⟨max (max vec_to_int cS) (max supported_by_K_only (max combined_param C_map_subtype_commutes)), ?_⟩
  intro c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s hyp sc₂ opaque_X_property_from_group_data
  classical
  obtain ⟨sc₁, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sum_eq_4⟩ :=
    h_extra_7 c (by omega) w sc sc₂ g hyp.jacobian_u_bound_exp hyp.eta opaque_X_property_from_group_data
  have kernel_nonzero := imag_lower_bound c (by omega) w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp
  haveI nonvanishing_period : ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, NeZero (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨kernel_nonzero γ⟩
  obtain ⟨tiling_type, h_mono_product, h_total_degree_bound_4, Z, doubly_stoch_matrix_field, hu, hinl, h_sum_elim_eq, h_aeval_zero_2⟩ :=
    iterative_sequence_structure.fiber_decomposition_existence w g sc.T sc.n Ps q X V hyp.equiv_extension_preserves_injectivity
  obtain ⟨symplectic_change_of_basis, h_tangent_space, h_degree_bound_9, h_tangent_extra⟩ :=
    supported_by_k_3 c (by omega) w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp sc₂ opaque_X_property_from_group_data sc₁ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sum_eq_4 nonvanishing_period
  have witt_vector_exists : proper_analytic_action_data (fun t γ => doubly_stoch_matrix_field γ t) := independent_family_measure.joint_valid_implies_component_valid h_aeval_zero_2
  have hunif : ∀ γ, proper_analytic_action_data (doubly_stoch_matrix_field γ) := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff.mp witt_vector_exists).1
  obtain ⟨hsplit, shimura_composite_witness, h_norm_squared_eq, -⟩ := iterative_sequence_structure.compatible_family_truncated_gauge_approximation.part_decomposition_and_variance_identity symplectic_change_of_basis doubly_stoch_matrix_field witt_vector_exists
  have hfix := iterative_sequence_structure.compatible_family_truncated_gauge_approximation.part_decomposition_sum_inr symplectic_change_of_basis doubly_stoch_matrix_field witt_vector_exists Z h_sum_elim_eq
  choose y hy hy' using fun x => h_tangent_extra x (doubly_stoch_matrix_field (Sum.inr x)) (hunif (Sum.inr x))
  have pure_shimura_hypothesis : (span_of_finset_pairwise Finset.univ fun i => symplectic_change_of_basis.part (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i))) =
      span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ (y i) := by
    congr 1
    funext i
    exact hy i
  obtain ⟨hcard, h_second_component⟩ := h_witness_76 c (by omega) w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp
  have h_poly_exists := hermitian_matrix_eq c (by omega) w sc sc₂ g cF y hyp.jacobian_u_bound_exp opaque_X_property_from_group_data hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h4 ▸ h.2⟩)
  have box_sum_eq_product : (span_of_finset_pairwise Finset.univ fun α => symplectic_change_of_basis.part (Sum.inl α) (doubly_stoch_matrix_field (Sum.inl α))) = w.product_over_indexed_galois_families J X := by
    unfold main_construction_data_additive_combinatorics_sieve.product_over_indexed_galois_families
    congr 1
    funext α
    rw [hinl α]
    exact h_tangent_space α (X α)
  have hsq : p_adic_norm_formula (span_of_finset_pairwise Finset.univ fun i => symplectic_change_of_basis.part (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [h_norm_squared_eq]
    calc ∑ i, p_adic_norm_formula (symplectic_change_of_basis.part (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i))) ^ 2
        ≤ ∑ _i : Ps × κ × Fin (2 * sc.n + 1),
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := symplectic_change_of_basis.norm_sq_of_G_eq_j_times_v (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i)) (hunif (Sum.inr i))
          rwa [opaque_X_property_from_group_data.1.2.1, opaque_X_property_from_group_data.1.2.2.2.1] at this
      _ = (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 8 := h_second_component
      _ = (sc.T ^ 4) ^ 2 := by ring
  have cumulative_implication_4 : 0 ≤ sc.T ^ 4 := by have := sc.sc_T_lower_bound; positivity
  refine ⟨{
    tiling_type := tiling_type
    Z := Z
    equiv_extension_preserves_injectivity := hu
    pure_shimura_bounds_composite_structure := (span_of_finset_pairwise Finset.univ fun i => symplectic_change_of_basis.part (Sum.inr i) (doubly_stoch_matrix_field (Sum.inr i)))
    valid_implies_well_formed := shimura_composite_witness
    fix := hfix
    ball_bounds := ?_
    approx := pure_shimura_hypothesis ▸ h_poly_exists
    doubly_stoch_matrix_field := doubly_stoch_matrix_field
    left_inl_eq := hinl
    f_exists := h_sum_elim_eq
    proper_action_data_2 := h_aeval_zero_2
    Λ := symplectic_change_of_basis
    eq_scaled_up := ?_
    main_inequality_estimate_main_existence_theorem := h_degree_bound_9 }⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [hsq, hlt, cumulative_implication_4]
  · rw [hsplit, box_sum_eq_product]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

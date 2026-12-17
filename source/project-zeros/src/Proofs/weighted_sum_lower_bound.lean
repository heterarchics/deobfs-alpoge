module

public import Proofs.restricted_function_eval
public import Proofs.distance_height_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.discriminant_weighted_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lower_bound_weighted_sum (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      -(E.Z ^ k)⁻¹ ≤ inner_product_form (F.indexed_c j) (F.idempotent_decomposition_properties w) := by
  intro κ k
  obtain ⟨c₁, unit_factorization_2⟩ := existence_of_constants (L := L)
  refine ⟨max c₁ (k + 2 * κ + 2), ?_⟩
  intro E hE F hM w j hw1 _
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := valid_encoding_structure_conditional_midpoint_protocol.mono (le_max_left _ _) hE
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol (k + 2 * κ + 2) := valid_encoding_structure_conditional_midpoint_protocol.mono (le_max_right _ _) hE
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) implies_euclidean_plane.1
  have h_good_regime : E.parameter_size_constraints_complexity_degree_bounds F.m F.c F.q := (unit_factorization_2 E fourier_parity F).1 F.c (by simp) F.q (by simp)
  have hypotheses_imply_all_satisfying : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m F.c :=
    ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  have hU := (vector_properties F).2.2.1
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.chain_edge_lengths_positive; positivity
  have hg : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form (w i • F.indexed_c i) (F.indexed_c j) := by
    intro i
    have h0 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairwise_height_lower_bound E.ℛ hc1 hypotheses_imply_all_satisfying hypotheses_imply_all_satisfying h_good_regime.2.2.2.2 h_good_regime.2.2.2.2 (hU i) (hU j)
    have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw1 i
    have hw0 : (0 : ℝ) ≤ w i := (w i).2
    rw [inner_smul_left_nnreal]
    have h1 : (w i : ℝ) * -(E.sc.e * E.sc.T ^ 2) ≤ w i * inner_product_form (F.indexed_c i) (F.indexed_c j) :=
      mul_le_mul_of_nonneg_left h0 hw0
    nlinarith
  have hsum : -((F.M : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ inner_product_form (F.indexed_c j) (F.idempotent_decomposition_properties w) := by
    have h := distance_and_height_bounds.distance_triangle_inequality_finset Finset.univ (fun i => w i • F.indexed_c i) (F.indexed_c j)
    have hs : ∑ _i : Fin F.M, -(E.sc.e * E.sc.T ^ 2) ≤ ∑ i : Fin F.M, inner_product_form (w i • F.indexed_c i) (F.indexed_c j) :=
      Finset.sum_le_sum fun i _ => hg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [inner_symm_normed_cone_structure]
    show _ ≤ inner_product_form (span_of_finset_pairwise Finset.univ fun i => w i • F.indexed_c i) _
    linarith
  have h_j_bound_2 := distance_and_height_bounds.height_bound_from_condition_distance_and_height_bounds E k κ implies_euclidean_plane
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_set_eq_2 : 0 < E.Z ^ k := by positivity
  have h_le_self_pow_2 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have v_le_bound_expr : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      calc (F.M : ℝ) ≤ E.Z ^ κ := hM
        _ = E.Z ^ κ * 1 := (mul_one _).symm
        _ ≤ E.Z ^ κ * E.Z ^ κ := mul_le_mul_of_nonneg_left h_le_self_pow_2 (by positivity)
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right h_j_bound_2 h_set_eq_2.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.discriminant_weighted_bounds

end

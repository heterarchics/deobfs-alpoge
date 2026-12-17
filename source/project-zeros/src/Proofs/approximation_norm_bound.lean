module
public import Proofs.restricted_function_eval
public import Proofs.height_bound_constants
public import Proofs.normed_cone_integral_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.energy_decay_and_main_inequality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : bounded_measurable_function L), bounded_measurable_function.is_pull_family E.g F.m a₀ → bounded_measurable_function.is_pull_family E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) →
      norm_from_origin (E.S.residual_map (E.ℛ.sieve_map_definition a₀ F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k))) ≤
        E.Z ^ (κ + 3) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := crt_combining_and_approximation_framework.single_var_weight_sq_bound (L := L)
  obtain ⟨c₂, h₂⟩ := crt_combining_and_approximation_framework.exists_cubic_bound_on_automorphism_distance (L := L)
  obtain ⟨c₃, h₃⟩ := existence_of_constants (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F hM a₀ a₁ ha₀ ha₁ _ _ => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.sc_T_lower_bound])
  have hi : ∀ (a : bounded_measurable_function L) (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q), E.parameter_size_constraints_complexity_degree_bounds F.m a q → uniform_random_variable X →
      norm_from_origin (E.ℛ.sieve_map_definition a q X) ≤ 2 * E.Z ^ 2 := by
    intro a q _ X ha hX
    rw [← spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
    have hsq := h₁ E (hE.mono (by omega)) F.m q a X ha hX
    have hg := h₂ E (hE.mono (by omega)) F.m a ha.2.2.2.1 ha.2.2.1
    have h0 := norm_nonneg_normed_cone_structure_3 (E.eval_S a q X)
    have iterate_height_growth : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  have h_good_regime := (h₃ E (hE.mono (by omega)) F).1 F.y (by simp) F.q₁ (by simp)
  have hU := vector_properties F
  have hx := hi a₀ F.q F.X ⟨F.m_ge_one, F.m_le_n, F.m_le_z, ha₀, F.adm⟩ hU.1
  have hk : ∀ k, norm_from_origin (E.ℛ.sieve_map_definition a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)) ≤ 2 * E.Z ^ 2 := fun k =>
    hi a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k) ⟨F.m_ge_one, F.m_le_n, F.m_le_z, ha₁, h_good_regime.2.2.2.2⟩
      (norm_integral_bounds.X_z_satisfies E hU.2.1 k)
  rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
  have h1 := additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_seminorm (E.ℛ.sieve_map_definition a₀ F.q F.X) (span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k))
  have h2 := (height_bound_constants.finset_sum_norm_triangle Finset.univ fun k => E.ℛ.sieve_map_definition a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
  have h_set_eq_2 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hQ : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have e1 : (F.M : ℝ) * (2 * E.Z ^ 2) ≤ E.Z ^ κ * (2 * E.Z ^ 2) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have e2 : 2 * E.Z ^ 2 ≤ E.Z ^ κ * (2 * E.Z ^ 2) := le_mul_of_one_le_left (by positivity) h_set_eq_2
  have eval_rename_sum_inr_eq_aeval_map : E.Z ^ κ * (4 * E.Z ^ 2) ≤ E.Z ^ κ * E.Z ^ 2 * E.Z := by
    have : 0 ≤ E.Z ^ κ * E.Z ^ 2 := by positivity
    nlinarith
  have bounded_rational_projection_from_linear_map : E.Z ^ (κ + 3) = E.Z ^ κ * E.Z ^ 2 * E.Z := by ring
  rw [bounded_rational_projection_from_linear_map]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.energy_decay_and_main_inequality

end

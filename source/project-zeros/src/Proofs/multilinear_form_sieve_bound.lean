module
public import Proofs.restricted_function_eval
public import Proofs.matrix_transformed_decomposition
public import Proofs.energy_decay_approximation
public import Proofs.main_inequality_decay
public import Proofs.approximation_norm_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem energy_decay_and_main_inequality.bound_N_times_T_inv (E : main_structure_spectral_character_approximation L) (k κ' : ℕ) :
    (E.Z ^ (k + 1))⁻¹ + E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h1 : E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ' + 1 = κ' + (k + 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos h_z_nonneg κ').ne', one_mul]
  have h2 : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by rw [pow_succ, mul_inv]
  have h3 : E.Z⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_z_nonneg k)
  rw [h1, h2]
  nlinarith

theorem multilinear_form_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : bounded_measurable_function L) (w : Fin F.M → ℝ≥0), bounded_measurable_function.is_pull_family E.g F.m a₀ → bounded_measurable_function.is_pull_family E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a₀ F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)))
        (E.S.residual_map (F.idempotent_decomposition_properties w)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨scalar_multiple_of_set_sequence, hT⟩ := energy_decay_and_main_inequality.top (L := L)
  obtain ⟨cN, hN⟩ := energy_decay_and_main_inequality.norm (L := L) κ
  obtain ⟨c_in_o, hO⟩ := energy_decay_and_main_inequality.main_inequality_decay hH κ (k + 1)
  obtain ⟨sigma_embedding_s_component, hD⟩ := energy_decay_and_main_inequality.Z_satisfies_relation hH κ (k + (κ + 3) + 1)
  refine ⟨scalar_multiple_of_set_sequence + cN + c_in_o + sigma_embedding_s_component, fun E hE F hM a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw => ?_⟩
  have intro_hypothesis : ∀ c', c' ≤ scalar_multiple_of_set_sequence + cN + c_in_o + sigma_embedding_s_component → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun _ h => hE.mono h
  obtain ⟨W, h_unique_2, h_e0_snd, h_witness_46⟩ := hT E (intro_hypothesis scalar_multiple_of_set_sequence (by omega)) F
  have h1 := hO E (intro_hypothesis c_in_o (by omega)) F hM W h_unique_2 h_e0_snd a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw
  have h2 := hD E (intro_hypothesis sigma_embedding_s_component (by omega)) F hM W h_unique_2 h_witness_46 w hw
  have h3 := hN E (intro_hypothesis cN (by omega)) F hM a₀ a₁ ha₀ ha₁ hs₀ hs₁
  have h4 := (abs_le.1 (normed_smul_metric_space.cross_inner_product_approx
    (E.S.residual_map (E.ℛ.sieve_map_definition a₀ F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition a₁ F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)))
    (E.S.residual_map (F.idempotent_decomposition_properties w))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)))).2
  have h5 := mul_le_mul h3 h2 dist_nonneg (pow_nonneg (le_trans (by norm_num) E.lower_bound_z) _)
  have reduction_coordinate_height_dichotomy := energy_decay_and_main_inequality.bound_N_times_T_inv E k (κ + 3)
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end

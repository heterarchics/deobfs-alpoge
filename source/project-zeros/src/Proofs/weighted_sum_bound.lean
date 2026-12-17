module

public import Proofs.measurable_partition_fiber
public import Proofs.reduction_distance_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open partition_weights_and_step_functions

theorem weighted_sum_squared_bound : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : product_finite_type → vec_mod_q E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → is_admissible_packing E.w E.sc m q → uniform_random_variable X →
      norm_from_origin (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X) ^ 2 ≤
        E.eta_times_n1_minus_one * (E.product_of_G.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 5, ?_⟩
  intro E hE m r q _ σ X hm hrm witt_map_eq hmn hσ h_sigma_2 hr hq hX
  have h_sigma_exists : ∀ j, 0 ≤ σ j := fun j => by
    linarith [hσ (le_max_left j r), hr (max j r) (le_max_right j r)]
  have hon : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) :=
    step_function_family_is_simple E (fun τ j k => weight_bounded_by_one_partition_fiber_structure E r (fun _ _ k => h_sigma_2 k) τ j k)
      (fun τ j k => weight_antitone_in_k E r (fun _ _ => hσ) τ j k)
      (fun τ j k hk => weight_vanishes_beyond_r E _ (le_trans hrm hk) τ j)
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) :=
    ⟨hm, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hon⟩
  have hcR : k + 5 ≤ E.nat_matrix_to_real := hE.1
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) (by omega) hypotheses_imply_all_satisfying hypotheses_imply_all_satisfying hq hX
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h1
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < E.sc.T := by linarith
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have norm_sum_pos : 0 < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega : k + 5 ≠ 0)) hE.2.1
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have hp : E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 4))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos h_t_pos_2 _) hp)) (sq_nonneg _)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [show k + 4 = (k + 2) + 2 by ring, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_pos h_t_pos_2 2).ne', mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (pow_pos norm_sum_pos _) (pow_le_pow_left₀ norm_sum_pos.le hZT _)
  have hy2 : norm_from_origin (E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X) ^ 2 ≤
      automorphism_family_distance m (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) + (E.Z ^ (k + 2))⁻¹ := by
    have := (abs_le.mp h1).2
    linarith
  have gram_det_result := energy_sum_identity E (fun _ => σ) hrm (fun _ j => h_sigma_exists j) (fun _ j => h_sigma_2 j)
  rw [Finset.sum_const, nsmul_eq_mul] at gram_det_result
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold main_structure_spectral_character_approximation.A
    exact Real.coe_toNNReal _ (mul_nonneg E.g.beta_pos_x.le norm_sum_pos.le)
  have h_set_eq_2 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, mul_comm ((E.Z ^ k)⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_pos norm_sum_pos 2).ne', one_mul]
  rw [normed_smul_metric_space.norm_smul_nnreal, mul_pow]
  calc (E.A : ℝ) ^ 2 * norm_from_origin (E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) q X) ^ 2 ≤
        (E.A : ℝ) ^ 2 * (automorphism_family_distance m (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) (E.weighted_step_function (E.multi_pair_truncation (fun _ => σ) r)) +
          (E.Z ^ (k + 2))⁻¹) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
    _ = E.eta_times_n1_minus_one * (E.product_of_G.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
        rw [mul_add, gram_det_result, ← h_set_eq_2, hA]
        ring

end spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds

end

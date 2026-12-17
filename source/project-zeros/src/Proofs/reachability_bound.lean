module
public import Proofs.diophantine_approximation_stability
public import Proofs.reduction_distance_bounds
public import Proofs.cardinality_automorphism_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework.reachability_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduction_bound_le_T : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable X →
      norm_from_origin (E.ℛ.sieve_map_definition a q X) ≤ E.Z ^ 2 := by
  obtain ⟨cG, hG⟩ := exists_cubic_bound_on_automorphism_distance (L := L)
  refine ⟨cG + 2, ?_⟩
  intro E hE m q _ a X hF hX
  have norm_inv_two_complex_le_one : 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hF.1, hF.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hF.2.2.2.1⟩
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) norm_inv_two_complex_le_one hypotheses_imply_all_satisfying hypotheses_imply_all_satisfying hF.2.2.2.2 hX
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h1
  have h_coeff_eq_5 := (abs_le.mp h1).2
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx norm_inv_two_complex_le_one
    have hpos : 0 < E.sc.T ^ E.nat_matrix_to_real := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := hG E (main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (by omega) hE) m a hF.2.2.2.1 hF.2.2.1
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_last_result : (1 : ℝ) ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have iterate_height_growth : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z :=
    mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds (pow_nonneg (by linarith) 3)
  have hsq : norm_from_origin (E.ℛ.sieve_map_definition a q X) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by
    have h4 : (E.Z ^ 2) ^ 2 = E.Z ^ 3 * E.Z := by ring
    rw [h4]
    nlinarith
  exact (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 hsq

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework.reachability_bound

end

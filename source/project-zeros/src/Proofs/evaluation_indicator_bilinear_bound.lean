module

public import Proofs.sieve_weight_lower_bound_2
import Proofs.diophantine_approximation_stability
import Proofs.weighted_sum_truncation
import Proofs.reduction_distance_bounds
import Proofs.log_integral_indicator_bounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.energy_and_field_height_existence_thresholds.squared_remainder_bound_2

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace cone_module_product_expansion

open Classical

theorem evaluation_indicator_formula (E : main_structure_spectral_character_approximation L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) (μ : ℝ) :
    (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j f) τ' d μ : ℝ) =
      if τ' = τ ∧ d < f ∧ j < E.alg_closure_zmod_p_unitary_approximation_setup then (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ else 0 := by
  have h : ∀ j' : ℕ, (if d < main_structure_spectral_character_approximation.single_embedding_indicator τ j f τ' j' then (E.union_of_sets_for_block j').indicator (1 : ℝ → ℝ≥0) μ
      else 0) = if j' = j then (if τ' = τ ∧ d < f then (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ≥0) μ else 0)
      else 0 := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      by_cases hτ : τ' = τ <;> simp [main_structure_spectral_character_approximation.single_embedding_indicator, hτ]
    · simp [main_structure_spectral_character_approximation.single_embedding_indicator, hj]
  simp only [main_structure_spectral_character_approximation.mk_word]
  rw [Finset.sum_congr rfl fun j' _ => h j']
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hμ : μ ∈ E.union_of_sets_for_block j <;> by_cases hτ : τ' = τ <;> by_cases hd : d < f <;>
    by_cases hj : j < E.alg_closure_zmod_p_unitary_approximation_setup <;> simp [hμ, hτ, hd, hj]

theorem nonnegativity_of_evaluation_indicator_and_bilinear_form_bound (E : main_structure_spectral_character_approximation L) : 0 ≤ E.eta_times_n1_minus_one := by
  have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
  exact mul_nonneg (by linarith) E.g.h_eta_pos_4.le

theorem integral_of_indicator_times_ratio (E : main_structure_spectral_character_approximation L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j f) τ' d μ : ℝ) *
        E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j f) τ' d μ / μ =
      if τ' = τ ∧ d < f ∧ j < E.alg_closure_zmod_p_unitary_approximation_setup then E.eta_times_n1_minus_one else 0 := by
  simp_rw [evaluation_indicator_formula]
  by_cases h : τ' = τ ∧ d < f ∧ j < E.alg_closure_zmod_p_unitary_approximation_setup
  · simp only [if_pos h]
    have hlo : 0 < E.exponential_threshold_diophantine_approximation_main_10 j := mul_pos E.g.beta_pos_x (Real.exp_pos _)
    have e : (fun μ : ℝ => (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ * (E.union_of_sets_for_block j).indicator 1 μ / μ) =
        fun μ => (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator (1 : ℝ → ℝ) μ * 1 / μ := by
      funext μ
      rw [log_integral_indicator_bounds.set_index_unique E j]
      by_cases hμ : μ ∈ Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) <;> simp [hμ]
    rw [e, log_integral_indicator_bounds.integral_indicator_over_mu_eq_log hlo
      (le_mul_of_one_le_right hlo.le (Real.one_le_exp (nonnegativity_of_evaluation_indicator_and_bilinear_form_bound E))),
      mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
  · simp only [if_neg h, mul_zero, zero_div, integral_zero]

theorem bilinear_form_bound_evaluation_indicator_and_bilinear_form_bound (E : main_structure_spectral_character_approximation L) (τ : L ≃ₐ[ℚ] L) (j f m : ℕ) :
    automorphism_family_distance m (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j f)) (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j f)) ≤
      f * ((E.N₁ : ℝ) * E.g.η) := by
  have hlen := nonnegativity_of_evaluation_indicator_and_bilinear_form_bound E
  unfold automorphism_family_distance weighted_integral_sum_additive_combinatorics_sieve
  simp_rw [integral_of_indicator_times_ratio]
  have log_height_bound : ∀ (τ' : L ≃ₐ[ℚ] L) (d : ℕ), (if τ' = τ ∧ d < f ∧ j < E.alg_closure_zmod_p_unitary_approximation_setup then E.eta_times_n1_minus_one else 0) ≤
      if τ' = τ then E.eta_times_n1_minus_one * (if (d : ℝ) < f then 1 else 0) else 0 := by
    intro τ' d
    by_cases hτ : τ' = τ <;> by_cases hd : d < f <;> by_cases hj : j < E.alg_closure_zmod_p_unitary_approximation_setup <;> simp [hτ, hd, hj, hlen]
  have left_kernel_of_one_minus_eps : E.eta_times_n1_minus_one ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    exact mul_le_mul_of_nonneg_right (by linarith) E.g.h_eta_pos_4.le
  calc ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ ∧ d < f ∧ j < E.alg_closure_zmod_p_unitary_approximation_setup then E.eta_times_n1_minus_one else 0)
      ≤ ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ then E.eta_times_n1_minus_one * (if (d : ℝ) < f then 1 else 0) else 0) :=
        Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun d _ => log_height_bound τ' d
    _ = E.eta_times_n1_minus_one * ∑ d ∈ Finset.range m, (if (d : ℝ) < f then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single τ (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ τ) h)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => if_pos rfl
    _ ≤ E.eta_times_n1_minus_one * f := mul_le_mul_of_nonneg_left (log_integral_indicator_bounds.sum_indicator_le_m m f) hlen
    _ ≤ f * ((E.N₁ : ℝ) * E.g.η) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg _)

end cone_module_product_expansion

theorem squared_remainder_bound : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (X : product_finite_type → vec_mod_q E.w.D q),
      E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j f)) q → uniform_random_variable X →
      norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j f)) q X) ^ 2 ≤
        f * ((E.N₁ : ℝ) * E.g.η) + (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m q _ τ j f X hF hX
  have h_c_sq_bound : 4 ≤ E.nat_matrix_to_real := hE.1
  have norm_inv_two_complex_le_one : 2 ≤ E.nat_matrix_to_real := by omega
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.mk_word (main_structure_spectral_character_approximation.single_embedding_indicator τ j f)) :=
    ⟨hF.1, hF.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hF.2.2.2.1⟩
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) norm_inv_two_complex_le_one hypotheses_imply_all_satisfying hypotheses_imply_all_satisfying hF.2.2.2.2 hX
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h1
  have h_coeff_eq_5 := (abs_le.mp h1).2
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have iterated_tower_bounds_2 : 0 < E.sc.T ^ 2 := pow_pos (by linarith) 2
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 2)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have hp : E.sc.T ^ 4 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx h_c_sq_bound
    have h4 : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ := he.trans (inv_anti₀ (pow_pos (by linarith) 4) hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right h4 iterated_tower_bounds_2.le
      _ = (E.sc.T ^ 2)⁻¹ := by
          rw [show E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 by ring, mul_inv, mul_assoc, inv_mul_cancel₀ iterated_tower_bounds_2.ne',
            mul_one]
  have hg := cone_module_product_expansion.bilinear_form_bound_evaluation_indicator_and_bilinear_form_bound E τ j f m
  linarith

end spectral_character_approximation.energy_and_field_height_existence_thresholds.squared_remainder_bound_2

end

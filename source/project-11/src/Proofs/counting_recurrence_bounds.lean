import Proofs.place_height_structures

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem count_recurrence_succ (N q d t u j : ℕ) :
    secondary_sequence_with_step N q d t u (j + 1) = 4 * (recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + composite_bound_function_witt_vector_filtration_2 N q d t) + 2 + energy_coefficient N q d t u := rfl

theorem count_recurrence_succ2 (N q d t u j : ℕ) :
    recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 2) = recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + composite_bound_function_witt_vector_filtration_2 N q d t + (d - 1) * secondary_sequence_with_step N q d t u
                                                      (j + 1) := rfl

theorem auxiliary_real_valued_identity (N q d t u : ℕ) (hd : 1 ≤ d) :
    (energy_coefficient N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (cubic_expansion_param N q d t * ((2 * quadratic_form_height_and_lattice_definitions N q d t +
      1 / (2 * scaled_product_param N q d t)) * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) + composite_bound_function_witt_vector_filtration_2 N q d t * N)) := by
  have he : 0 < scaled_product_param N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have coroot_commutes_with_other_e : (scaled_product_param N q d t : ℝ) ≠ 0 := by positivity
  simp only [energy_coefficient]; push_cast; field_simp; ring

theorem weighted_recurrence_identity (N q d t u j : ℕ) (h' : ℝ) :
    weighted_sum_sequence N q d t u h' (j + 1) = (d : ℝ) * (cubic_expansion_param N q d t * ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * scaled_product_param N q d t)) *
      scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) + composite_bound_function_witt_vector_filtration_2 N q d t * N) + (1 + 1 / (4 * d)) * h' * recursive_sequence_bound_witt_vector_filtration_2 N q d t u
          (j + 2) :=
  rfl

theorem nonneg_real_combination (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem lower_bound_on_count (N q d t u : ℕ) : (u + 1) * N ≤ grand_bound_to_the_eight N q d t u := by
  unfold grand_bound_to_the_eight
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem main_real_inequality_height_and_lattice_definitions {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (h_diag_bound : 0 ≤ γ) (h_e_eq_zero : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (h_nu_in_lattice : 1 ≤ N * (u + 1) * h') (h_product_nonneg_3 : 1 / K ≤ h')
    (height_bound_with_discriminant_height_and_lattice_definitions : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have h_min_spec : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have eval_rename_sum_inr_eq_aeval_map : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left h_diag_bound h_nu_in_lattice
  have bounded_rational_projection_from_linear_map : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have bounded_height_and_index_main_implication : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have nonzero_weight_existence_main_implication_chains_2 : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX h_min_spec
  rw [e1]
  nlinarith [e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_product_nonneg_3]

theorem second_stage_bound_main_result : second_stage_bound_condition := by
  intro N q d t u h' x J hN hd left_kernel_of_one_minus_eps hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h' := by nlinarith
  have h_nu_in_lattice : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ grand_bound_to_the_eight N q d t u := by exact_mod_cast lower_bound_on_count N q d t u
  have h_eta : (0 : ℝ) < grand_bound_to_the_eight N q d t u := by nlinarith
  have h_product_nonneg_3 : 1 / (grand_bound_to_the_eight N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ h_eta]; nlinarith [mul_le_mul_of_nonneg_left hK height_bound_with_discriminant_height_and_lattice_definitions.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ left_kernel_of_one_minus_eps]; exact hx
  have h_alg_map_nonzero : (recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 2) : ℝ) =
      recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + composite_bound_function_witt_vector_filtration_2 N q d t + ((d : ℝ) - 1) * secondary_sequence_with_step N q d t u (j + 1) := by
    rw [count_recurrence_succ2]; push_cast [Nat.cast_sub hd]; ring
  have h_extra_15 : (secondary_sequence_with_step N q d t u (j + 1) : ℝ) =
      4 * ((recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) : ℝ) + composite_bound_function_witt_vector_filtration_2 N q d t) + 2 + energy_coefficient N q d t u := by
    rw [count_recurrence_succ]; push_cast; ring
  rw [auxiliary_real_valued_identity N q d t u hd] at h_extra_15
  refine ⟨?_, ?_⟩
  · rw [weighted_recurrence_identity]
    exact add_nonneg (nonneg_real_combination _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) height_bound_with_discriminant_height_and_lattice_definitions.le) (Nat.cast_nonneg _))
  · rw [weighted_recurrence_identity, h_alg_map_nonzero]
    exact main_real_inequality_height_and_lattice_definitions hd' (nonneg_real_combination _ _ _ _ _ _)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (h_extra_15.trans (by ring)) h_nu_in_lattice h_product_nonneg_3 height_bound_with_discriminant_height_and_lattice_definitions hxJ

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2

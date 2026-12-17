module
public import Proofs.energy_function_bounds
public import Proofs.trunc_matrix_coeff_bound
public import Proofs.matrix_map_height_identities
public import Proofs.field_element_coloring
public import Proofs.trace_house_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

namespace log_scaled_upper_bounds

theorem log_monotone_H (H is_real_vector : ℕ) (hH : 1 ≤ H) :
    Real.log 2 ≤ Real.log (2 * H * ((is_real_vector : ℝ) + 1)) := by
  have one_le_h : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ is_real_vector := Nat.cast_nonneg _
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem x_le_scaled_log_ratio (H is_real_vector : ℕ) (hH : 1 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ x / Real.log 2 * Real.log (2 * H * ((is_real_vector : ℝ) + 1)) := by
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := log_monotone_H H is_real_vector hH
  calc x = x / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ linear_le_tower.ne']
    _ ≤ x / Real.log 2 * Real.log (2 * H * ((is_real_vector : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hx linear_le_tower.le)

theorem log_product_upper_bound_log_scaled_upper_bounds (H is_real_vector e : ℕ) (hH : 1 ≤ H) (he : e - 1 ≤ 2 * is_real_vector) {supported_by_K_only : ℝ} (supported_by_k_3 : 1 ≤ supported_by_K_only) :
    ((2 * is_real_vector : ℕ) : ℝ) * Real.log (supported_by_K_only * (2 * (H : ℝ)) ^ (e - 1)) ≤
      2 * (Real.log supported_by_K_only / Real.log 2) * (((is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * H * ((is_real_vector : ℝ) + 1))) +
        4 * (((is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * H * ((is_real_vector : ℝ) + 1))) := by
  have one_le_h : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ is_real_vector := Nat.cast_nonneg _
  set ℓ := Real.log (2 * H * ((is_real_vector : ℝ) + 1)) with hℓ
  have nonneg_l : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_monotone_H H is_real_vector hH)
  have lead_coeff_ne_zero : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  have h_x_le_log_ratio := x_le_scaled_log_ratio H is_real_vector hH lead_coeff_ne_zero
  rw [← hℓ] at h_x_le_log_ratio
  have log_bound_8 : Real.log (supported_by_K_only * (2 * (H : ℝ)) ^ (e - 1)) =
      Real.log supported_by_K_only + ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he1 : ((e - 1 : ℕ) : ℝ) ≤ 2 * is_real_vector := by exact_mod_cast he
  have log_nonneg_7 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have h_log_nonneg_16 : Real.log (2 * (H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have pm_identity : ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) ≤ (2 * is_real_vector) * ℓ :=
    mul_le_mul he1 h_log_nonneg_16 log_nonneg_7 (by positivity)
  have ev_negation_identity := mul_le_mul_of_nonneg_left pm_identity (by positivity : (0 : ℝ) ≤ 2 * is_real_vector)
  have q_bracket_bound := mul_le_mul_of_nonneg_left h_x_le_log_ratio (by positivity : (0 : ℝ) ≤ 2 * is_real_vector)
  have h_poly_coeff_nonneg : 0 ≤ Real.log supported_by_K_only / Real.log 2 := div_nonneg lead_coeff_ne_zero (Real.log_pos (by norm_num)).le
  have four_arg_typed_product : (is_real_vector : ℝ) * (Real.log supported_by_K_only / Real.log 2 * ℓ) ≤ ((is_real_vector : ℝ) + 1) ^ 2 * (Real.log supported_by_K_only / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have field_extension_rational_function_closure : (is_real_vector : ℝ) * is_real_vector * ℓ ≤ ((is_real_vector : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) nonneg_l
  rw [log_bound_8]; push_cast
  linarith only [q_bracket_bound, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure]

theorem real_inequality_bound_log_real_inequality_bounds (H is_real_vector e : ℕ) (hH : 1 ≤ H) (he1 : 1 ≤ e) (e2_intertwining : e ≤ 2 * is_real_vector) :
    3 * entropy_bound_m (e + 2 * (2 * is_real_vector)) ≤ 72 * (((is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * H * ((is_real_vector : ℝ) + 1))) := by
  have one_le_h : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ is_real_vector := Nat.cast_nonneg _
  have log_two_le_log_prime := log_monotone_H H is_real_vector hH
  set ℓ := Real.log (2 * H * ((is_real_vector : ℝ) + 1)) with hℓ
  have nonneg_l : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) log_two_le_log_prime
  have hm1 : (1 : ℝ) ≤ (e : ℝ) + 2 * (2 * is_real_vector) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he1
    linarith
  have h_one_le_pow_19 : (e : ℝ) + 2 * (2 * is_real_vector) ≤ 6 * ((is_real_vector : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * is_real_vector := by exact_mod_cast e2_intertwining
    linarith
  have z_sub_x_ne_zero : Real.log (8 * (2 * H * ((is_real_vector : ℝ) + 1))) = 3 * Real.log 2 + ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hle : Real.log (2 * ((e : ℝ) + 2 * (2 * is_real_vector))) ≤ Real.log (8 * (2 * H * ((is_real_vector : ℝ) + 1))) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have nonvanishing_log_representation : Real.log (2 * ((e : ℝ) + 2 * (2 * is_real_vector))) ≤ 4 * ℓ := by linarith
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * (2 * is_real_vector))) := Real.log_nonneg (by linarith)
  have hmul : ((e : ℝ) + 2 * (2 * is_real_vector)) * Real.log (2 * ((e : ℝ) + 2 * (2 * is_real_vector))) ≤
      (6 * ((is_real_vector : ℝ) + 1)) * (4 * ℓ) := mul_le_mul h_one_le_pow_19 nonvanishing_log_representation h_log_nonneg_29 (by linarith)
  have hnl : ((is_real_vector : ℝ) + 1) * ℓ ≤ ((is_real_vector : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) nonneg_l
  simp only [entropy_bound_m]; push_cast
  linarith only [hmul, hnl]

theorem scaled_linear_upper_bound (H is_real_vector e : ℕ) (hH : 1 ≤ H) (e2_intertwining : e ≤ 2 * is_real_vector) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((e : ℝ) + 2 * (2 * is_real_vector)) * x ≤
      18 * (x / Real.log 2) * (((is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * H * ((is_real_vector : ℝ) + 1))) := by
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ is_real_vector := Nat.cast_nonneg _
  have hxB := x_le_scaled_log_ratio H is_real_vector hH hx
  set ℓ := Real.log (2 * H * ((is_real_vector : ℝ) + 1)) with hℓ
  have nonneg_l : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_monotone_H H is_real_vector hH)
  have hB0 : 0 ≤ x / Real.log 2 := div_nonneg hx (Real.log_pos (by norm_num)).le
  have h_one_le_pow_19 : (e : ℝ) + 2 * (2 * is_real_vector) ≤ 6 * ((is_real_vector : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * is_real_vector := by exact_mod_cast e2_intertwining
    linarith
  have r1 : ((e : ℝ) + 2 * (2 * is_real_vector)) * x ≤ (6 * ((is_real_vector : ℝ) + 1)) * (x / Real.log 2 * ℓ) :=
    mul_le_mul h_one_le_pow_19 hxB hx (by linarith)
  have r2 : ((is_real_vector : ℝ) + 1) * (x / Real.log 2 * ℓ) ≤ ((is_real_vector : ℝ) + 1) ^ 2 * (x / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [r1, r2]

end log_scaled_upper_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem exists_nonneg_bound_for_energy : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.is_real_vector →
    -h.normalized_degree (E.atom_collection e) ≤ energy_plus_log_correction h c E := by
  obtain ⟨supported_by_K_only, supported_by_k_3, hnorm⟩ := trace_house_bound.matrix_to_vector_house_bound h
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_discr_nonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have lead_coeff_ne_zero : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  have h_poly_coeff_nonneg : 0 ≤ Real.log supported_by_K_only / Real.log 2 := div_nonneg lead_coeff_ne_zero linear_le_tower.le
  have hB0 : 0 ≤ Real.log (Fintype.card h.D) / Real.log 2 := div_nonneg h_discr_nonneg linear_le_tower.le
  refine ⟨2 * (Real.log supported_by_K_only / Real.log 2) + 76 + 18 * (Real.log (Fintype.card h.D) / Real.log 2),
    by positivity, ?_⟩
  intro k E e he1 e2_intertwining
  obtain ⟨hw, is_homogeneous_2⟩ := field_element_coloring_bound.field_element_sum_bound_field_element_coloring_bound h E
  have h_grh_height : E.atom_collection e =
      (matrix_submodule_construction.lam E.z E.R).preimage_2 ((block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e).map (algebraMap (𝓞 L) L)) :=
    evaluation_via_mapped_construction (algebraMap (𝓞 L) L) E.tomatrix_step_function_data_structure E.parameterized_level_map E.cast E.one e
  have one_le_h : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have house_pow_le_pow_house : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have hN : (1 : ℝ) ≤ supported_by_K_only * (2 * (E.H : ℝ)) ^ (e - 1) := one_le_mul_of_one_le_of_one_le supported_by_k_3 house_pow_le_pow_house
  have hnt : matrix_bounded_by_entropy_decomposition_determinant (at_4 h.b (toF (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e))) (supported_by_K_only * (2 * (E.H : ℝ)) ^ (e - 1)) :=
    hnorm _ _ (fun i j => house_bound_iterated_matrix E.parameterized_level_map E.bound E.R e i j)
  have key := Ext.height_image_matrix_lower_bound h.toExt _ hw (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e) hN hnt
  have hG : h.normalized_degree ((matrix_submodule_construction.lam E.z E.R).preimage_2 (toF (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e))) = h.normalized_degree (E.atom_collection e) := by
    rw [h_grh_height]
  have card_eq_rank_sum : Fintype.card (matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) = 2 * E.is_real_vector := matrix_submodule_construction.card_fintype_eq_double_sum E.R
  rw [hG, card_eq_rank_sum, Fintype.card_fin] at key
  have l1 := log_scaled_upper_bounds.log_product_upper_bound_log_scaled_upper_bounds E.H E.is_real_vector e E.one_le (by omega) supported_by_k_3
  have choice_q_H_pi_bound := log_scaled_upper_bounds.real_inequality_bound_log_real_inequality_bounds E.H E.is_real_vector e E.one_le he1 e2_intertwining
  have m_divisible_by_three := log_scaled_upper_bounds.scaled_linear_upper_bound E.H E.is_real_vector e E.one_le e2_intertwining h_discr_nonneg
  unfold energy_plus_log_correction
  push_cast at key l1
  linarith only [key, is_homogeneous_2, l1, choice_q_H_pi_bound, m_divisible_by_three]

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay

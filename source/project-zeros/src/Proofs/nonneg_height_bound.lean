module
public import Proofs.rat_integral_functional
public import Proofs.trunc_matrix_coeff_bound
public import Proofs.matrix_map_height
public import Proofs.field_element_coloring_bound
public import Proofs.trace_house_bound

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace nonneg_constant_height_bound
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem existence_of_nonneg_constant : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k),
    -∑ v, h.rat_integral_def (E.z v) - c * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * (E.total_rank_sum + 1)) ≤ h.normalized_degree (E.step_infimum_submodule (2 * E.total_rank_sum)) := by
  obtain ⟨supported_by_K_only, supported_by_k_3, hnorm⟩ := trace_house_bound.matrix_to_vector_house_bound h
  set K0 : ℝ := 2 * Real.log supported_by_K_only + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have h_log_nonneg_43 : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  have h_log_nonneg_45 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_log_12_le : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have k0_nonneg : 0 ≤ K0 := by rw [hK0]; linarith
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg k0_nonneg linear_le_tower.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.total_rank_sum + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.total_rank_sum := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.total_rank_sum + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have h_log_height_nonneg_4 : 0 ≤ X := le_trans linear_le_tower.le hX2
  obtain ⟨h_analytic_on_ball, h_sum_bound_13⟩ := field_element_coloring_bound.field_element_sum_bound_field_element_coloring_bound h E
  have h_grh_height : E.step_infimum_submodule (2 * E.total_rank_sum) = (matrix_submodule_construction.lam E.z E.R).preimage_2 (toF (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R (2 * E.total_rank_sum))) :=
    evaluation_via_mapped_construction (algebraMap (𝓞 L) L) E.tomatrix_step_function_data_structure E.parameterized_level_map (fun v => E.cast v) E.one (2 * E.total_rank_sum)
  have h_coeff_bound_2 : ∀ i j, NumberField.house ((block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R (2 * E.total_rank_sum) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.total_rank_sum - 1) :=
    fun i j => house_bound_iterated_matrix E.parameterized_level_map (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.total_rank_sum) i j
  have hN1 : (1 : ℝ) ≤ supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.total_rank_sum - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.total_rank_sum - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.height_image_matrix_lower_bound h.toExt (matrix_submodule_construction.lam E.z E.R) h_analytic_on_ball (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R (2 * E.total_rank_sum)) hN1
    (hnorm (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R (2 * E.total_rank_sum)) _ h_coeff_bound_2)
  have hcard : Fintype.card (matrix_submodule_construction.sigma_type_of_fin_pairs E.R) = 2 * E.total_rank_sum := matrix_submodule_construction.card_fintype_eq_double_sum _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [h_grh_height]
  have log_bound_26 : Real.log (supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.total_rank_sum - 1)) ≤ Real.log supported_by_K_only + 2 * (E.total_rank_sum : ℝ) * X := by
    have h_intertwining : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ h_intertwining.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log h_intertwining (by nlinarith)
    have h_last_bound_3 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.total_rank_sum - 1 : ℕ) : ℝ) ≤ 2 * (E.total_rank_sum : ℝ) := by
      have : 2 * E.total_rank_sum - 1 ≤ 2 * E.total_rank_sum := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.total_rank_sum - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have filter_eval_clear_denominator : entropy_bound_m (2 * E.total_rank_sum + 2 * (2 * E.total_rank_sum)) ≤ 6 * (E.total_rank_sum : ℝ) * (Real.log 12 + X) := by
    unfold entropy_bound_m
    have he : ((2 * E.total_rank_sum + 2 * (2 * E.total_rank_sum) : ℕ) : ℝ) = 6 * (E.total_rank_sum : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.total_rank_sum with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.total_rank_sum := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.total_rank_sum : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have product_term_definition : 2 * (E.total_rank_sum : ℝ) * Real.log (supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.total_rank_sum - 1)) ≤
      2 * (E.total_rank_sum : ℝ) * (Real.log supported_by_K_only + 2 * (E.total_rank_sum : ℝ) * X) :=
    mul_le_mul_of_nonneg_left log_bound_26 (by positivity)
  have parameter_bundle_sections : (E.total_rank_sum : ℝ) ≤ (E.total_rank_sum : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.total_rank_sum with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.total_rank_sum := by exact_mod_cast h0
      nlinarith
  have coordinate_projection_convergence : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ linear_le_tower.ne'] at this
  have wronskian_valuation_bounds : (E.total_rank_sum : ℝ) * K0 ≤ (E.total_rank_sum : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right parameter_bundle_sections k0_nonneg) (mul_le_mul_of_nonneg_left coordinate_projection_convergence (by positivity))
  have G2 : (E.total_rank_sum : ℝ) * X ≤ (E.total_rank_sum : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right parameter_bundle_sections h_log_height_nonneg_4
  have valuation_power_algebraic : (E.total_rank_sum : ℝ) * Real.log 12 * 18 + (E.total_rank_sum : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.total_rank_sum : ℝ) * Real.log supported_by_K_only * 2 = (E.total_rank_sum : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [product_term_definition, filter_eval_clear_denominator, wronskian_valuation_bounds, G2, valuation_power_algebraic, h_sum_bound_13, hcomap]

end nonneg_constant_height_bound
end additive_combinatorics_sieve.Field

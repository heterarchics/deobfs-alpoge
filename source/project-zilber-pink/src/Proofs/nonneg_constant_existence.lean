module
public import Proofs.vojta_integral_functional
public import Proofs.trunc_matrix_coeff_bound
public import Proofs.matrix_map_height_identities
public import Proofs.field_element_coloring
public import Proofs.trace_house_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace nonneg_constant_height_bound
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem existence_of_nonneg_constant : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k),
    -∑ v, h.conductor_sum (E.z v) - c * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * (E.is_real_vector + 1)) ≤ h.normalized_degree (E.atom_collection (2 * E.is_real_vector)) := by
  obtain ⟨supported_by_K_only, supported_by_k_3, hnorm⟩ := trace_house_bound.matrix_to_vector_house_bound h
  set K0 : ℝ := 2 * Real.log supported_by_K_only + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have h_log_nonneg_20 : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  have h_log_nonneg_22 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_log_12_le : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have k0_nonneg : 0 ≤ K0 := by rw [hK0]; linarith
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg k0_nonneg linear_le_tower.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.is_real_vector + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.is_real_vector + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have h_log_height_nonneg_3 : 0 ≤ X := le_trans linear_le_tower.le hX2
  obtain ⟨h_analytic_on_ball_2, h_sum_bound_11⟩ := field_element_coloring_bound.field_element_sum_bound_field_element_coloring_bound h E
  have h_grh_height : E.atom_collection (2 * E.is_real_vector) = (matrix_submodule_construction.lam E.z E.R).preimage_2 (toF (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R (2 * E.is_real_vector))) :=
    evaluation_via_mapped_construction (algebraMap (𝓞 L) L) E.tomatrix_step_function_data_structure E.parameterized_level_map (fun v => E.cast v) E.one (2 * E.is_real_vector)
  have h_coeff_bound_2 : ∀ i j, NumberField.house ((block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R (2 * E.is_real_vector) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector - 1) :=
    fun i j => house_bound_iterated_matrix E.parameterized_level_map (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.is_real_vector) i j
  have hN1 : (1 : ℝ) ≤ supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.height_image_matrix_lower_bound h.toExt (matrix_submodule_construction.lam E.z E.R) h_analytic_on_ball_2 (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R (2 * E.is_real_vector)) hN1
    (hnorm (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R (2 * E.is_real_vector)) _ h_coeff_bound_2)
  have hcard : Fintype.card (matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) = 2 * E.is_real_vector := matrix_submodule_construction.card_fintype_eq_double_sum _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [h_grh_height]
  have log_bound_8 : Real.log (supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector - 1)) ≤ Real.log supported_by_K_only + 2 * (E.is_real_vector : ℝ) * X := by
    have h_intertwining : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ h_intertwining.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log h_intertwining (by nlinarith)
    have h_last_bound_4 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.is_real_vector - 1 : ℕ) : ℝ) ≤ 2 * (E.is_real_vector : ℝ) := by
      have : 2 * E.is_real_vector - 1 ≤ 2 * E.is_real_vector := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.is_real_vector - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have filter_eval_clear_denominator : entropy_bound_m (2 * E.is_real_vector + 2 * (2 * E.is_real_vector)) ≤ 6 * (E.is_real_vector : ℝ) * (Real.log 12 + X) := by
    unfold entropy_bound_m
    have he : ((2 * E.is_real_vector + 2 * (2 * E.is_real_vector) : ℕ) : ℝ) = 6 * (E.is_real_vector : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.is_real_vector : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have solve_linear_system : 2 * (E.is_real_vector : ℝ) * Real.log (supported_by_K_only * (2 * (E.H : ℝ)) ^ (2 * E.is_real_vector - 1)) ≤
      2 * (E.is_real_vector : ℝ) * (Real.log supported_by_K_only + 2 * (E.is_real_vector : ℝ) * X) :=
    mul_le_mul_of_nonneg_left log_bound_8 (by positivity)
  have uniform_scaling_bound : (E.is_real_vector : ℝ) ≤ (E.is_real_vector : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast h0
      nlinarith
  have surjectivity_from_section : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ linear_le_tower.ne'] at this
  have h_main_conjunction : (E.is_real_vector : ℝ) * K0 ≤ (E.is_real_vector : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right uniform_scaling_bound k0_nonneg) (mul_le_mul_of_nonneg_left surjectivity_from_section (by positivity))
  have G2 : (E.is_real_vector : ℝ) * X ≤ (E.is_real_vector : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right uniform_scaling_bound h_log_height_nonneg_3
  have ad_cubed_eq_ad : (E.is_real_vector : ℝ) * Real.log 12 * 18 + (E.is_real_vector : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.is_real_vector : ℝ) * Real.log supported_by_K_only * 2 = (E.is_real_vector : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [solve_linear_system, filter_eval_clear_denominator, h_main_conjunction, G2, ad_cubed_eq_ad, h_sum_bound_11, hcomap]

end nonneg_constant_height_bound
end additive_combinatorics_sieve.Field

module
public import Proofs.rat_integral_functional
public import Proofs.padic_measure_submodule
public import Proofs.step_norm_house_bound
public import Proofs.unipotent_transfer_identity
public import Proofs.energy_quadratic_bounds
public import Proofs.nonneg_height_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

end masking_structure

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem eventual_property_existence : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.unipotent_vector_height_bound supported_by_K_only := by
  classical
  obtain ⟨c1, hc1, reduce_polynomial_identity_to_S⟩ := step_norm_house.log_difference_inequality h
  obtain ⟨c2, norm_inv_two_complex_le_one, htop⟩ := nonneg_constant_height_bound.existence_of_nonneg_constant h
  refine ⟨c2 + 8 * c1, fun supported_by_K_only supported_by_k_3 => ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  set d : ℝ := (Fintype.card h.D : ℝ) with hd
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    have : 0 < Fintype.card h.D := by rw [← Module.finrank_eq_card_basis h.b]; exact Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have h_matrix_eq : E.total_rank_sum = k * R := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  set m : ℝ := c1 * ((E.total_rank_sum : ℝ) + 1) * Real.log (4 * d * ((E.total_rank_sum : ℝ) + 1)) with hm
  have hD := unipotent_transfer.unipotent_transfer_identity h E hQ hg
  have hsum : ∑ j ∈ Finset.range (2 * E.total_rank_sum), -h.normalized_degree ((E.support_pair ((Q : L), 1)).step ((E.total_rank_sum : ℝ) - j)) ≤
      ∑ j ∈ Finset.range (2 * E.total_rank_sum), (-(h.normalized_degree (E.step_infimum_submodule (j + 1)) - h.normalized_degree (E.step_infimum_submodule j)) +
        Real.log Q * (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).sup_value + m) :=
    Finset.sum_le_sum fun j hj => by
      have := reduce_polynomial_identity_to_S E hQ hg (Finset.mem_range.1 hj)
      rw [hm]; linarith
  have h_telescope_result : ∑ j ∈ Finset.range (2 * E.total_rank_sum), (h.normalized_degree (E.step_infimum_submodule (j + 1)) - h.normalized_degree (E.step_infimum_submodule j)) =
      h.normalized_degree (E.step_infimum_submodule (2 * E.total_rank_sum)) - h.normalized_degree (E.step_infimum_submodule 0) := Finset.sum_range_sub (fun j => h.normalized_degree (E.step_infimum_submodule j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.total_rank_sum), (-(h.normalized_degree (E.step_infimum_submodule (j + 1)) - h.normalized_degree (E.step_infimum_submodule j)) +
        Real.log Q * (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).sup_value + m) =
      -(h.normalized_degree (E.step_infimum_submodule (2 * E.total_rank_sum)) - h.normalized_degree (E.step_infimum_submodule 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.total_rank_sum), (E.tomatrix_step_function_data_structure.make_bound_element (j + 1)).sup_value +
        ((2 * E.total_rank_sum : ℕ) : ℝ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, h_telescope_result, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD, energy_lower_bounds_and_inequality_chains.homomorphism_vanishes_at_zero h E] at hsum
  have hΓ := htop E
  have main_theorem_assembly_3 := energy_lower_bounds_and_inequality_chains.sum_weights_bounded h E
  have hoff := energy_lower_bounds_and_inequality_chains.holds_for_positive_Q h E hg hQ
  have h_scaled_bound_12 := energy_lower_bounds_and_inequality_chains.energy_lower_bound_via_quadratic_form h E (p := ((Q : L), 1)) hoff.1
  rw [E.tomatrix_step_function_data_structure.step_id_on_valid hoff] at h_scaled_bound_12
  have extended_node_to_base : ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) := fun v => by
    simp [energy_lower_bounds_and_inequality_chains.E_g_eq_algebraMap h E hg]
  simp only [extended_node_to_base] at h_scaled_bound_12
  have h_mul_le_19 := mul_le_mul_of_nonneg_left (main_theorem_assembly_3.trans h_scaled_bound_12) hL
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have composed_bound_ge_one : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have h_rank_sum_2 : (E.total_rank_sum : ℝ) = k * R := by exact_mod_cast h_matrix_eq
  have h_h_bound : (E.H : ℝ) = k := by exact_mod_cast hH
  obtain ⟨four_le_pow_d, h_poly_coeff_nonneg, hB0, k_at_least_three, valuation_compat, h_k_le_d⟩ := energy_lower_bounds_and_inequality_chains.real_inequality_chain_for_d_k_R moller_column_decomposition from_membership composed_bound_ge_one
  set Λ : ℝ := Real.log (4 * d * (k : ℝ) ^ 2 * R) with hΛ
  have h_norm_nonzero : 0 ≤ Λ := Real.log_nonneg four_le_pow_d
  have height_log_bound : Real.log (2 * E.H * ((E.total_rank_sum : ℝ) + 1)) ≤ Λ := by
    rw [h_h_bound, h_rank_sum_2]; exact Real.log_le_log (by positivity) h_poly_coeff_nonneg
  have log_b_nonneg_2 : Real.log (4 * d * ((E.total_rank_sum : ℝ) + 1)) ≤ 2 * Λ := by
    rw [h_rank_sum_2, hΛ, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hB0
  have hcast : ((2 * E.total_rank_sum : ℕ) : ℝ) = 2 * (E.total_rank_sum : ℝ) := by push_cast; ring
  rw [hcast] at hsum
  have hsq : (E.total_rank_sum : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [h_rank_sum_2]; ring
  have h_log_height_nonneg_4 : 0 ≤ (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by positivity
  have hX : (k : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right k_at_least_three (by positivity)
  have hA : c2 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * ((E.total_rank_sum : ℝ) + 1)) ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hsq]
    calc c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (2 * E.H * ((E.total_rank_sum : ℝ) + 1))
        ≤ c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Λ := mul_le_mul_of_nonneg_left height_log_bound (mul_nonneg norm_inv_two_complex_le_one h_log_height_nonneg_4)
      _ ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX norm_inv_two_complex_le_one) h_norm_nonzero
  have h_log_nonneg_59 : 0 ≤ Real.log (4 * d * ((E.total_rank_sum : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ E.total_rank_sum := Nat.cast_nonneg _
    nlinarith)
  have hB1 := energy_lower_bounds_and_inequality_chains.product_inequality_bound hc1 (by positivity) h_rank_sum_2 (by rw [h_rank_sum_2]; exact valuation_compat) h_log_nonneg_59 log_b_nonneg_2
  have h_k_le_k_sq : ((k : ℝ) * R) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  rw [h_k_le_k_sq] at hB1
  have hB : 2 * (E.total_rank_sum : ℝ) * m ≤ 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hm]
    refine hB1.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 8 * c1)) h_norm_nonzero
    linarith [this]
  have hC : (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ ≤ supported_by_K_only * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right supported_by_k_3 (by positivity)) h_norm_nonzero
  have hC' : supported_by_K_only * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ = supported_by_K_only * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ := by ring
  have hAB : c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ + 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ =
      (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by ring
  show h.rat_integral_def (E.support_pair ((Q : L), 1)) ≤ ∑ v, h.rat_integral_def (E.z v) +
      Real.log Q * (∑ v, inner_product_form (E.z v) (E.mk_step_function_data.support_pair (-((v : ℕ) : L), 1)) - norm_from_origin (E.support_pair ((Q : L), 1)) ^ 2) +
      supported_by_K_only * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ
  linarith

end masking_structure

end additive_combinatorics_sieve.Field

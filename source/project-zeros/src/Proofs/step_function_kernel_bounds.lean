module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.box_approximation_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds.step_function_and_kernel_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.main_approximation_existence

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem step_function_measurable_step_function_properties_3 (P : grid_function_type) (h η : ℝ) (j : ℕ) : Measurable (P.iterative_join h η j) := by
  unfold grid_function_type.iterative_join
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem step_function_bounded_step_function_properties_3 (P : grid_function_type) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.iterative_join h η j μ ≤ B := by
  unfold grid_function_type.iterative_join; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem step_function_admissible (P : grid_function_type) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop m (P.iterative_join h η) := by
  refine ⟨step_function_measurable_step_function_properties_3 P h η, ⟨B, step_function_bounded_step_function_properties_3 P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold grid_function_type.iterative_join; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [grid_function_type.iterative_join, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem kernel_bounded_by_one_step_function_properties_3 (i j : ℕ) (k : ℤ) : sieve_construction_estimates.op_a r η k₀ i j k ≤ 1 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem kernel_vanishes_large_j (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem kernel_antitone_j (i j : ℕ) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i (j + 1) k ≤ sieve_construction_estimates.op_a r η k₀ i j k := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem conditional_selector_bounded_by_one (i j : ℕ) (k : ℤ) : conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k ≤ 1 := by
  unfold conditional_selector
  split_ifs <;> first
      | exact kernel_bounded_by_one_step_function_properties_3 i j k
      | exact le_refl _
      | exact zero_le

private theorem conditional_weight_function_bounded_by_two_r (i j : ℕ) (k : ℤ) :
    conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold conditional_weight_function
  split_ifs
  · calc (r : ℝ≥0) * sieve_construction_estimates.op_a r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (kernel_bounded_by_one_step_function_properties_3 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem conditional_selector_vanishes_for_large_j (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k = 0 := by
  unfold conditional_selector
  split_ifs <;> first
      | rfl
      | exact kernel_vanishes_large_j hr i hj k
      | (exfalso; omega)

private theorem conditional_weight_function_vanishes_for_large_j (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k = 0 := by
  unfold conditional_weight_function
  split_ifs <;> first
      | rfl
      | rw [kernel_vanishes_large_j hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem conditional_selector_antitone_in_j (i j : ℕ) (k : ℤ) :
    conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) (j + 1) k ≤ conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k := by
  unfold conditional_selector
  split_ifs <;> first
      | exact kernel_antitone_j i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem conditional_weight_function_antitone_in_j (i j : ℕ) (k : ℤ) :
    conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) (j + 1) k ≤ conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k := by
  unfold conditional_weight_function
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (kernel_antitone_j i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem at_most_one_step_function_and_kernel_properties (i l j : ℕ) (k : ℤ) : main_approximation_existence.weighted_average_matrix_entry h η β r k₀ i l j k ≤ 1 := by
  unfold main_approximation_existence.weighted_average_matrix_entry
  refine div_le_one_of_le₀ ?_ zero_le
  calc ((ceiling_step_count β r - l : ℕ) : ℝ≥0) * conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k
        + conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k
      ≤ ((ceiling_step_count β r - l : ℕ) : ℝ≥0) * 1 + 2 * (r : ℝ≥0) :=
        add_le_add (mul_le_mul_of_nonneg_left (conditional_selector_bounded_by_one i j k) zero_le) (conditional_weight_function_bounded_by_two_r i j k)
    _ = ((ceiling_step_count β r - l : ℕ) : ℝ≥0) + 2 * r := by rw [mul_one]

private theorem monotone_decreasing_in_j_step_function_and_kernel_properties (i l j : ℕ) (k : ℤ) :
    main_approximation_existence.weighted_average_matrix_entry h η β r k₀ i l (j + 1) k ≤ main_approximation_existence.weighted_average_matrix_entry h η β r k₀ i l j k := by
  unfold main_approximation_existence.weighted_average_matrix_entry
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact add_le_add (mul_le_mul_of_nonneg_left (conditional_selector_antitone_in_j i j k) zero_le) (conditional_weight_function_antitone_in_j i j k)

private theorem vanishes_for_large_j_step_function_and_kernel_properties (hr : 0 < r) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    main_approximation_existence.weighted_average_matrix_entry h η β r k₀ i l j k = 0 := by
  unfold main_approximation_existence.weighted_average_matrix_entry
  rw [conditional_selector_vanishes_for_large_j hr i hj k, conditional_weight_function_vanishes_for_large_j hr i hj k, mul_zero, zero_add, zero_div]

theorem predicate_holds_for_construction_step_function_and_kernel_properties {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i l : ℕ) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (matrix_to_function_main_approximation_existence h η β r k₀ i l) := by
  have hr : 0 < r := hN.h_r_ge_one_2
  exact step_function_admissible _ n 1 (at_most_one_step_function_and_kernel_properties i l) (monotone_decreasing_in_j_step_function_and_kernel_properties i l)
    (fun j k hj => vanishes_for_large_j_step_function_and_kernel_properties hr i l (le_trans hrn hj) k)

theorem construction_bounded_by_one {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) (i l m : ℕ) (μ : ℝ) :
    matrix_to_function_main_approximation_existence h η β r k₀ i l m μ ≤ 1 := by
  exact step_function_bounded_step_function_properties_3 _ 1 (at_most_one_step_function_and_kernel_properties i l) m μ

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds.step_function_and_kernel_properties

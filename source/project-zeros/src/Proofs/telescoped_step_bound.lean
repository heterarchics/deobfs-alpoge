module
public import Proofs.step_shift_energy_bounds
public import Proofs.height_step_submodule_bounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace euclidean_step_telescoping_bounds
open matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ} (ν : geometric_data A) {𝔓 : Fin k → Finset Nat.Primes}

theorem difference_lower_bound (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.degree_plus_weighted_log ν (E.step_infimum_submodule (j + 1)) - d.degree_plus_weighted_log ν (E.step_infimum_submodule j) + finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule j) * ht p - 2 * entropy_bound_m (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        finite_strict_complete_distance.is_pow_of_succ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_weight_at_prime ℓ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))
        ((A.pl ℓ).base_point ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.lub_value (E.step_infimum_submodule (j + 1)) (row_vector_from_pair p (j + 1)) ≤ d.degree_plus_weighted_log ν ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) := by
  have hw := matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin
  have hvol := d.degree_lower_bound_partial_sum ν (row_vector_from_pair p (j + 1)) (hw (j + 1)) _
    ((Finset.disjoint_biUnion_left Finset.univ _ _).2 fun v _ => hν v)
  rw [step_recurrence_succ E hp j, step_equals E hp j, Finset.sum_biUnion fun v _ w _ hvw => hd hvw] at hvol
  have hτ : (∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      finite_strict_complete_distance.is_pow_of_succ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) - ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_weight_at_prime ℓ ((E.support_pair (int_pair_to_rat_pair p)).step
        (E.total_rank_sum - j)) ((A.pl ℓ).base_point ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_relative_measure ℓ (row_vector_from_pair p (j + 1)) (E.step_infimum_submodule (j + 1)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun ℓ _ => ?_
    have h := step_equals E hp j ▸ energy_step_inequality ℓ E d hp v (j + 1)
    nlinarith [Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)]
  linarith [height_drop_after_step d ν hc (hw j)]

theorem sum_beta_bound (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.total_rank_sum, d.lub_value (E.step_infimum_submodule (j + 1)) (row_vector_from_pair p (j + 1)) ≤
      j * ht p * finite_strict_complete_distance.is_pow_of_succ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) + V j + 3 * entropy_bound_m (4 * E.total_rank_sum + 1)) :
    d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) + ht p * (norm_from_origin (E.support_pair (int_pair_to_rat_pair p)) ^ 2 - E.total_rank_sum ^ 2) +
      (E.total_rank_sum + (E.support_pair (int_pair_to_rat_pair p)).step_mean) * ∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.support_pair (int_pair_to_rat_pair p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.total_rank_sum), V j -
      d.corrected_integral_def ν (E.support_pair (int_pair_to_rat_pair p)) := by
  set G := ∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ
  set B : ℕ → ℝ := fun j => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_weight_at_prime ℓ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))
    ((A.pl ℓ).base_point ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (2 * E.total_rank_sum)) => show d.degree_plus_weighted_log ν (E.step_infimum_submodule (j + 1)) -
      d.degree_plus_weighted_log ν (E.step_infimum_submodule j) + ht p * (finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule j) - j * finite_strict_complete_distance.is_pow_of_succ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))) +
      G * finite_strict_complete_distance.is_pow_of_succ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) - B j - V j - 5 * entropy_bound_m (4 * E.total_rank_sum + 1) ≤
        d.degree_plus_weighted_log ν ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) by
    have hj := Finset.mem_range.1 hj
    linarith [difference_lower_bound d E ν hc hp hd hν j, hV j hj, entropy_bound_m_is_monotone (show 2 * j + 1 ≤ 4 * E.total_rank_sum + 1 by omega)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => d.degree_plus_weighted_log ν (E.step_infimum_submodule j)), ← Finset.sum_sub_distrib,
    sum_step_identity E hp, step_function_sum_equals_R_plus_norm (bound_at_infinity E hp), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD := d.height_as_finite_sum_of_step ν (matroid_structure_entropy_decomposition_determinant_3.field_element_property E.tomatrix_step_function_data_structure E.fin (int_pair_to_rat_pair p)) (bound_at_infinity E hp)
  rw [sum_Ioc_eq_range_reindex E.total_rank_sum (fun a => d.degree_plus_weighted_log ν ((E.support_pair (int_pair_to_rat_pair p)).step a))] at hD
  have h0 : d.degree_plus_weighted_log ν (E.step_infimum_submodule 0) = 0 := (congrArg _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty (E.step_infimum_submodule 0) ⊥)).trans (d.degree_bot_is_zero ν)
  have hB : ∑ j ∈ Finset.range (2 * E.total_rank_sum), B j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.support_pair (int_pair_to_rat_pair p)) (E.z v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_comm).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [← Finset.mul_sum, matroid_structure_entropy_decomposition_determinant_3.local_log_bilinear_form, matroid_structure_entropy_decomposition_determinant_3.local_bilinear_form_as_sum_of_steps ℓ (bound_at_infinity E hp) _ ((A.pl ℓ).g_lipschitz_and_bilinear_bound _ (E.z v)).2.1,
      sum_Ioc_eq_range_reindex E.total_rank_sum (fun a => A.local_weight_at_prime ℓ ((E.support_pair (int_pair_to_rat_pair p)).step a) _)]
  have hm := real_inequality_bound_log_real_inequality_bounds E.total_rank_sum
  push_cast at hm hsum
  linarith

theorem per_step_bound_trivial (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) {j : ℕ} (hj : j < 2 * E.total_rank_sum) :
    d.lub_value (E.step_infimum_submodule (j + 1)) (row_vector_from_pair p (j + 1)) ≤
      j * ht p * finite_strict_complete_distance.is_pow_of_succ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) + 0 + 3 * entropy_bound_m (4 * E.total_rank_sum + 1) := by
  have h := height_bound_stepped_submodule d hc (matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin (j + 1))
  rw [step_equals E hp j] at h
  linarith [entropy_bound_m_is_monotone (show j + 2 ≤ 4 * E.total_rank_sum + 1 by omega), nonneg_entropy_decomposition_determinant_5 (j + 2)]

theorem continued_fraction_step_bound (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) {v : Fin k} (boolean_component_weight : E.parameterized_level_map v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.total_rank_sum) :
    d.lub_value (E.step_infimum_submodule (j + 1)) (row_vector_from_pair p (j + 1)) ≤ j * ht p * finite_strict_complete_distance.is_pow_of_succ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) +
      (d.entropy_with_trivial_index (step_submodule_from_function (E.z v) (E.R v)) (power_matrix_unit_fin (p.2 / p.1) (E.R v)) ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) -
        finite_strict_complete_distance.is_pow_of_succ ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * entropy_bound_m (4 * E.total_rank_sum + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [bounded_matrix_family.u, boolean_component_weight] using euclidean_value_nonzero E hp v
  have hle := height_bound_with_log_correction_euclidean_step_telescoping_bounds d h₀ h (E.fin v) (E.int v)
    (matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin (j + 1)) (ext_class_step_bound E boolean_component_weight (j + 1))
  rw [step_equals E hp j] at hle
  have hR : E.R v ≤ E.total_rank_sum := Finset.single_le_sum (fun w _ => Nat.zero_le (E.R w)) (Finset.mem_univ v)
  linarith [entropy_bound_m_is_monotone (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.total_rank_sum + 1 by omega)]

theorem sum_difference_identity {y : A.M.F} {R' : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.entropy_with_trivial_index (step_submodule_from_function z R) (power_matrix_unit_fin x R) (y.step (R' - j)) -
      finite_strict_complete_distance.is_pow_of_succ (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.cross_entropy_sum y z R' R x - (R' + y.step_mean) * ((R - z.step_mean) * Real.log |(x : ℝ)|) := by
  rw [entropy_structure.cross_entropy_sum, sum_Ioc_eq_range_reindex R' (fun a => d.entropy_with_trivial_index (step_submodule_from_function z R) (power_matrix_unit_fin x R) (y.step a) -
      finite_strict_complete_distance.is_pow_of_succ (y.step a) * (z.step_mean * Real.log |(x : ℝ)|)), ← step_function_sum_equals_R_plus_norm hy, Finset.sum_mul,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end euclidean_step_telescoping_bounds
end entropy_decomposition_determinant

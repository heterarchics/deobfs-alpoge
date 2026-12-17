module

public import Proofs.sieve_mass_height_bound
public import Proofs.exponential_sum_evaluation
public import Proofs.field_extension_coefficients
public import Proofs.log_product_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem sq_m_log_two_H_m_nonneg (H m : ℕ) : 0 ≤ (m : ℝ) ^ 2 * Real.log (2 * H * m) := by
  apply mul_nonneg (by positivity)
  simpa using log_product_nonneg_bilinear_height_log_bound 2 H m

theorem prime_sum_bound_by_divisor_function {k : ℕ} (E : bounded_matrix_family A k) (hR : 1 ≤ E.total_rank_sum) {e : ℕ} (he : e ≤ 2 * E.total_rank_sum + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.local_relative_measure P (matrix_submodule_construction.ratio_scale_factor E e) (matrix_submodule_construction.conditional_mid E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by
  have h := matrix_submodule_construction.degree_lower_bound_bounded_e E d hR he s
  have h0 := d.nonpos _ (matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin e)
  have hs : ∑ v, -d.D (E.z v) = -∑ v, d.D (E.z v) := by simp
  linarith

theorem holds_for_C_ge_90_bilinear_height_log_bound_2 {C : ℝ} (hC : 90 ≤ C) : d.sieve_decomposition_property C := by
  intro k E e he hR
  have hm := sq_m_log_two_H_m_nonneg E.H E.total_rank_sum
  refine ⟨?_, fun P => A.local_relative_measure P (matrix_submodule_construction.ratio_scale_factor E e) (matrix_submodule_construction.conditional_mid E e), fun P => ENNReal.toReal_nonneg,
    fun s => ?_, fun P E' h => matrix_submodule_construction.evaluation_difference_bound_matrix_submodule_construction E d h e⟩
  · have h := matrix_submodule_construction.degree_lower_bound_bounded_e E d hR he ∅
    simp only [Finset.sum_empty, add_zero] at h
    nlinarith
  · have h := prime_sum_bound_by_divisor_function d E hR he s
    nlinarith

theorem holds_for_C_ge_90_bilinear_height_log_bound_3 {C : ℝ} (hC : 90 ≤ C) : d.prime_weighted_height_increment C := by
  intro k E
  refine ⟨matrix_submodule_construction.energy_minus_max_def E, matrix_submodule_construction.invariant_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => matrix_submodule_construction.squared_norm_energy_shift E h hp hp', fun p hp => matrix_submodule_construction.squared_distance_energy_bound E h hp⟩⟩
  have hm := sq_m_log_two_H_m_nonneg E.H E.total_rank_sum
  rcases Nat.eq_zero_or_pos E.total_rank_sum with h0 | hR
  · have : ∀ P ∈ s, matrix_submodule_construction.energy_minus_max_def E P * Real.log P ≤ 0 := by
      intro P _
      have h1 := matrix_submodule_construction.truncation_upper_bound E d P
      rw [h0] at h1
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg _)
    have := Finset.sum_nonpos this
    rw [h0]; simpa using this
  · have hR1 : 1 ≤ E.total_rank_sum := hR
    calc ∑ P ∈ s, matrix_submodule_construction.energy_minus_max_def E P * Real.log P
        ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.total_rank_sum),
            A.local_relative_measure P (matrix_submodule_construction.ratio_scale_factor E (j + 1)) (matrix_submodule_construction.conditional_mid E (j + 1)) * Real.log P := by
          apply Finset.sum_le_sum
          intro P _
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (matrix_submodule_construction.truncation_upper_bound E d P) (Real.log_natCast_nonneg _)
      _ = ∑ j ∈ Finset.range (2 * E.total_rank_sum), ∑ P ∈ s,
            A.local_relative_measure P (matrix_submodule_construction.ratio_scale_factor E (j + 1)) (matrix_submodule_construction.conditional_mid E (j + 1)) * Real.log P :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (2 * E.total_rank_sum), (∑ v, d.D (E.z v) + 90 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ 2 * E.total_rank_sum + 1 := by
            have := Finset.mem_range.mp hj; omega
          exact prime_sum_bound_by_divisor_function d E hR1 hj' s
      _ = 2 * E.total_rank_sum * (∑ v, d.D (E.z v) + 90 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * E.total_rank_sum * (∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

end additive_combinatorics_sieve.entropy_admissibility

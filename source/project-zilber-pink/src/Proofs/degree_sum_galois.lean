import Proofs.padic_height_step_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k)

theorem degree_sum_range_reindexing (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

theorem log_prime_sum_degree_bound_group_action_invariance (h₀ : E.bounded_prime_predicate (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) * Real.log ℓ ≤
      d.deg (E.atom_collection e) - d.deg (E.atom_collection (e + 1)) + d.deg ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - e)) +
        4 * entropy_bound_m (2 * e + 2) := by
  have word := field_element_membership E.tomatrix_step_function_data_structure E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) ≤
      A.delta_i (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) :=
    (summable_log_primes_times (d.summable (padic_matrix_height_bounds.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : imag_det_def (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [imag_det_def]
  have im : g_S_bound (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) = (E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - e) := by
    have h := euclidean_step_telescoping_bounds.step_equals (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := padic_matrix_height_bounds.evaluation_bound_padic_matrix_height_bounds d (word (e + 1))
  have h₂ := padic_matrix_height_bounds.degree_bound_after_transform d (word e)
  have h₄ : entropy_bound_m (e + 1 + 1) ≤ entropy_bound_m (2 * e + 2) := entropy_bound_m_is_monotone (by omega)
  have h₅ : entropy_bound_m (2 * e + 1) ≤ entropy_bound_m (2 * e + 2) := entropy_bound_m_is_monotone (by omega)
  rw [entropy_structure.atom_2, padic_matrix_height_bounds.eval_recurrence_step E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith

theorem mod3_specialization_property_group_action_invariance : zero_sum_existence := by
  intro A d k E h₀ s
  have word := field_element_membership E.tomatrix_step_function_data_structure E.fin
  have hq : imag_det_def (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [imag_det_def]
  have scaled_ker_projection : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set (0, 1)) E.is_real_vector := by
    have h := euclidean_step_telescoping_bounds.bound_at_infinity (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.height_as_finite_sum_of_step (geometric_data.triv A) (field_element_property E.tomatrix_step_function_data_structure E.fin (0, 1)) scaled_ker_projection
  simp only [d.trivial_equals_D, d.trivial_degree_equals_deg] at hD
  have lhs : ∑ ℓ ∈ s, padic_matrix_height_bounds.ratio_P_n_Nprime E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.is_real_vector), ∑ ℓ ∈ s, A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) * Real.log ℓ := by
    simp only [padic_matrix_height_bounds.ratio_P_n_Nprime, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.D_nonneg_witness_weighted_valuation (E.fin v)
  unfold full_point
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.is_real_vector with hR | hR
  · have last_component_5 : d.D (E.box_sum_over_finite_set (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [last_component_5, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.is_real_vector),
        ∑ ℓ ∈ s, A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) * Real.log ℓ ≤
          (d.deg (E.atom_collection e) - d.deg (E.atom_collection (e + 1))) + d.deg ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - e)) +
            4 * entropy_bound_m (4 * E.is_real_vector) := fun e he => by
      have step := log_prime_sum_degree_bound_group_action_invariance d E h₀ s e
      have error_term_def : entropy_bound_m (2 * e + 2) ≤ entropy_bound_m (4 * E.is_real_vector) := entropy_bound_m_is_monotone (by have := Finset.mem_range.1 he; omega)
      linarith
    have telescoping_valuation_bound : ∑ e ∈ Finset.range (2 * E.is_real_vector), (d.deg (E.atom_collection e) - d.deg (E.atom_collection (e + 1))) =
        d.deg (E.atom_collection 0) - d.deg (E.atom_collection (2 * E.is_real_vector)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.is_real_vector), d.deg ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - e)) =
        -d.D (E.box_sum_over_finite_set (0, 1)) := by
      rw [degree_sum_range_reindexing, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, telescoping_valuation_bound, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have indicator_nnreal_module_map_teichmuller := matrix_submodule_construction.degree_lower_bound_bounded_e E d hR (e := 2 * E.is_real_vector) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at indicator_nnreal_module_map_teichmuller
    have top := d.nonpos _ (word 0)
    have error_term_def := padic_matrix_height_bounds.real_inequality_bound_log_real_inequality_bounds hR (padic_matrix_height_bounds.H_at_least_one E hR)
    linarith

end bounded_height_framework.E.global_zeta_properties

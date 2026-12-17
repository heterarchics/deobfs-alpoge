import Proofs.padic_height_step_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

variable {A : adelic_structure} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k)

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

theorem log_prime_sum_degree_bound_group_action_invariance (h₀ : E.twisted_all_steps_in_complement (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_for_index_i (e + 1)) * Real.log ℓ ≤
      d.deg (E.atom_for_index_i e) - d.deg (E.atom_for_index_i (e + 1)) + d.deg ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e)) +
        4 * entropy_bound_m (2 * e + 2) := by
  have word := mass_le_height_of_z_bound E.tomatrix_step_function_data_structure E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_for_index_i (e + 1)) ≤
      A.galois_action_hom (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_for_index_i (e + 1)) :=
    (summable_log_adic_invariant (d.summable (padic_matrix_height_bounds.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : int_pair_to_rat_pair (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [int_pair_to_rat_pair]
  have im : mapped_sub (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_for_index_i (e + 1)) = (E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e) := by
    have h := euclidean_step_telescoping_bounds.euclidean_step_equals_sequence_step (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := padic_matrix_height_bounds.valuation_bound_at_ev_zero d (word (e + 1))
  have h₂ := padic_matrix_height_bounds.degree_bound_after_transformation d (word e)
  have h₄ : entropy_bound_m (e + 1 + 1) ≤ entropy_bound_m (2 * e + 2) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  have h₅ : entropy_bound_m (2 * e + 1) ≤ entropy_bound_m (2 * e + 2) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  rw [entropy_structure.atom_2, padic_matrix_height_bounds.eval_degree_shift E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith

theorem mod3_specialization_property_group_action_invariance : spectrum_map_composition := by
  intro A d k E h₀ s
  have word := mass_le_height_of_z_bound E.tomatrix_step_function_data_structure E.fin
  have hq : int_pair_to_rat_pair (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [int_pair_to_rat_pair]
  have approximation_step_frobenius_approximation_convergence : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.ef (0, 1)) E.total_rank_sum := by
    have h := euclidean_step_telescoping_bounds.stepped_point_is_nonzero (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.defect_as_finite_sum (geometric_data.triv A) (mass_le_height_all_rational_points E.tomatrix_step_function_data_structure E.fin (0, 1)) approximation_step_frobenius_approximation_convergence
  simp only [d.trivial_defect_eq_D, d.trivial_degree_eq_deg] at hD
  have lhs : ∑ ℓ ∈ s, padic_matrix_height_bounds.prime_sum_coefficient E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.total_rank_sum), ∑ ℓ ∈ s, A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_for_index_i (e + 1)) * Real.log ℓ := by
    simp only [padic_matrix_height_bounds.prime_sum_coefficient, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.depth_nonnegative (E.fin v)
  unfold energy_sum_def
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.total_rank_sum with hR | hR
  · have last_component_2 : d.D (E.ef (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [last_component_2, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.total_rank_sum),
        ∑ ℓ ∈ s, A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_for_index_i (e + 1)) * Real.log ℓ ≤
          (d.deg (E.atom_for_index_i e) - d.deg (E.atom_for_index_i (e + 1))) + d.deg ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e)) +
            4 * entropy_bound_m (4 * E.total_rank_sum) := fun e he => by
      have step := log_prime_sum_degree_bound_group_action_invariance d E h₀ s e
      have error_term_def : entropy_bound_m (2 * e + 2) ≤ entropy_bound_m (4 * E.total_rank_sum) := scaled_c0_times_lambda_sq_is_monotone (by have := Finset.mem_range.1 he; omega)
      linarith
    have telescoping_valuation_bound : ∑ e ∈ Finset.range (2 * E.total_rank_sum), (d.deg (E.atom_for_index_i e) - d.deg (E.atom_for_index_i (e + 1))) =
        d.deg (E.atom_for_index_i 0) - d.deg (E.atom_for_index_i (2 * E.total_rank_sum)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.total_rank_sum), d.deg ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - e)) =
        -d.D (E.ef (0, 1)) := by
      rw [degree_sum_range_reindexing, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, telescoping_valuation_bound, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have indicator_nnreal_module_map_teichmuller := matrix_submodule_construction.degree_lower_bound_with_prime_set E d hR (e := 2 * E.total_rank_sum) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at indicator_nnreal_module_map_teichmuller
    have top := d.nonpos _ (word 0)
    have error_term_def := padic_matrix_height_bounds.constant_inequality_D0 hR (padic_matrix_height_bounds.height_at_least_one_height_and_prime_bounds E hR)
    linarith

end bounded_height_framework.E.global_zeta_properties

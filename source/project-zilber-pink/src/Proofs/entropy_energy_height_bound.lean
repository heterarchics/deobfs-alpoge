module

public import Proofs.elliptic_height_prime_bounds
public import Proofs.exponential_sum_evaluation
public import Proofs.nonneg_log_bound_inequality

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem log_two_n_nonneg_bilinear_height_log_bound (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem ht_nonneg_height_degree_bounds_3 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem log_doubling_inequality {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

theorem log_monotone_H {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) : Real.log (2 * m) ≤ Real.log (2 * H * m) := by
  apply Real.log_le_log (by positivity)
  nlinarith

theorem entropy_energy_bound {k : ℕ} (E : bounded_matrix_family A k) (ν : geometric_data A) :
    ∑ v, -d.corrected_integral_def ν (E.z v) - 360 * E.is_real_vector ^ 2 * (2 * Real.log (2 * E.H * E.is_real_vector)) ≤
      d.degree_plus_weighted_log ν (E.atom_collection (2 * E.is_real_vector)) := by
  have h := matrix_submodule_construction.degree_lower_bound_large_e E d ν (le_refl (2 * E.is_real_vector))
  rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | hR
  · simp only [h0, Nat.cast_zero, mul_zero] at h ⊢
    simpa using h
  · have hR1 : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast matrix_submodule_construction.H_at_least_one E hR
    have hl := log_doubling_inequality hH hR1
    push_cast at h
    nlinarith

theorem d_property_at_large_C {C : ℝ} (hC : 920 ≤ C) : d.elliptic_height_bound C := by
  intro k E p hc hp
  have hpe := (d_property_for_large_C_bilinear_height_log_bound_4 d (le_refl 200) E p (geometric_data.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  simp only [weighted_prime_log_sum_height_and_prime_bounds, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.trivial_degree_equals_deg, d.trivial_equals_D] at hpe
  have hg := entropy_energy_bound d E (geometric_data.triv A)
  simp only [d.trivial_degree_equals_deg, d.trivial_equals_D, Finset.sum_neg_distrib] at hg
  have h_approx_bound_22 := ht_nonneg_height_degree_bounds_3 p
  have hn : 0 ≤ ht p * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)) ^ 2 := mul_nonneg h_approx_bound_22 (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast matrix_submodule_construction.H_at_least_one E hR
    have hl := log_monotone_H hH hR1
    have h_last_bound_4 : 0 ≤ Real.log (2 * E.H  * E.is_real_vector) := Real.log_nonneg (by nlinarith)
    have hsq : (1 : ℝ) ≤ (E.is_real_vector : ℝ) ^ 2 := by nlinarith
    have h1 : 200 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.is_real_vector) ≤ 200 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector) := by
      have := mul_le_mul_of_nonneg_left   hl (by positivity : (0 : ℝ) ≤ 200 * E.is_real_vector ^ 2)
      linarith
    have h2 : 920 * ((E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector)) ≤ C * ((E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector)) :=
      mul_le_mul_of_nonneg_right hC (by   positivity)
    nlinarith

end additive_combinatorics_sieve.entropy_admissibility

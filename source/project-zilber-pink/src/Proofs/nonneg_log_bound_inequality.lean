module

public import Proofs.elliptic_height_prime_bounds
public import Proofs.telescoped_step_bound
public import Proofs.log_product_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem nonneg_R_sq_log_2R (R : ℕ) : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
  apply mul_nonneg (by positivity)
  have h : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem d_property_for_large_C_bilinear_height_log_bound_4 {C : ℝ} (hC : 200 ≤ C) : d.main_inequality_property_height_and_prime_bounds C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hm : 200 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.is_real_vector) ≤ C * E.is_real_vector ^ 2 * Real.log (2 * E.is_real_vector) := by
    have := nonneg_R_sq_log_2R E.is_real_vector
    nlinarith
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := euclidean_step_telescoping_bounds.sum_beta_bound d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => euclidean_step_telescoping_bounds.per_step_bound_trivial d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold weighted_prime_log_sum_height_and_prime_bounds
    linarith
  · have h := euclidean_step_telescoping_bounds.sum_beta_bound d E ν hc hp hd hν
      (fun j => d.entropy_with_trivial_index (step_submodule_from_function (E.z v₀) (E.R v₀)) (power_matrix_unit_fin (p.2 / p.1) (E.R v₀))
          ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j)) -
        finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j)) * (E.R v₀ * Real.log |((p.2 / p.1 : ℚ) : ℝ)|))
      (fun j hj => euclidean_step_telescoping_bounds.continued_fraction_step_bound d E hp hv₀ hlt hj)
    have hs := euclidean_step_telescoping_bounds.sum_difference_identity d (euclidean_step_telescoping_bounds.bound_at_infinity E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)
    rw [hs] at h
    unfold weighted_prime_log_sum_height_and_prime_bounds
    nlinarith

end additive_combinatorics_sieve.entropy_admissibility

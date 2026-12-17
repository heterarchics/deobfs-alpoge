import Proofs.uniform_growth_lower_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.spectral_gap_data
open Matrix MvPolynomial Filter Topology almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open theta_series_lie_algebra (limit_point_condition)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)
theorem rational_num_bound {d c m : ℕ} {R h u : ℝ} (pair_relation_def : 0 ≤ R) (a : ((d : ℝ) + 2) ^ m * (R + 1) < h * d) (m1 : c + 1 ≤ m)
    (b : u ≤ ((d : ℝ) + 2) ^ c * (R + 1)) : 1 ≤ h ∧ u / h ≤ (1 / 2) ^ (m - (c + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' m1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h0 : 0 < h := by_contra fun z => (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 z) d0).not_gt
    ((by positivity : (0 : ℝ) < (d + 2) ^ (n + (c + 1)) * (R + 1)).trans a)
  have ax_schining_main : 1 ≤ ((d : ℝ) + 2) ^ c * (R + 1) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have e : ((d : ℝ) + 2) ^ (n + (c + 1)) * (R + 1) = (d + 2) ^ n * ((d + 2) ^ c * (R + 1)) * (d + 2) := by ring
  rw [e] at a
  generalize ((d : ℝ) + 2) ^ c * (R + 1) = W at a b ax_schining_main
  have k : ((d : ℝ) + 2) ^ n * W < h := lt_of_mul_lt_mul_right (a.trans_le (mul_le_mul_of_nonneg_left (by linarith) h0.le)) (by linarith)
  have matrix_left_inverse : (2 : ℝ) ^ n * W ≤ h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two (by linarith) n) (by linarith)).trans k.le
  refine ⟨(one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) ax_schining_main).trans matrix_left_inverse, ?_⟩
  rw [Nat.add_sub_cancel, _root_.one_div_pow, div_le_div_iff₀ h0 (by positivity), one_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans matrix_left_inverse

end almost_complex_lattice_automorphic.Z.spectral_gap_data

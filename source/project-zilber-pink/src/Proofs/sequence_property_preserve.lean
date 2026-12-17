import Proofs.monotone_in_bound
import Proofs.inverse_square_sum_bounds
import Proofs.equiv_positive_definite

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.is_homomorphism_on
open almost_complex_lattice_automorphic K group_action_analytic_chart_data.rho_structure
theorem summand_weight (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) {F : ℕ → ℕ} (g : fast_growing_structure F) (co : image_density_property F) (sz : prop_holds_diophantine_approximation_and_covering_5 F) : prop_holds_diophantine_approximation_and_covering_11 (iterate_99 F) := fun D R b s l => by
  obtain ⟨c, -⟩ := uniform_property_wrapper.at co g s 0 1
  obtain ⟨z, -⟩ := uniform_property_wrapper.at sz g s 0 1
  obtain ⟨_, _, p, -⟩ := (cn D).2.2.2.2
  have s1 := iterate_preserves_domain g s 1
  replace l := (A_9i_le_iterated_F g R (i := 1) (j := 9) (k := 2)).trans (iterate_bound_by_threshold g l)
  generalize F^[1] R = r at c z s1 l
  have : sc_reaches_class (sc_from_ack_two s1.1) D.n 0 := ⟨s1.2.1.1⟩
  have k := inverse_square_sum_bounds.product_sum_inverse_abs_square_bound (f := fun (γ : D.tag_of 3) (q : Fin D.n × Fin D.n) => γ.1.1 q.1 q.2) fun γ δ e =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
  have n : ∀ γ : D.tag_of 3, 0 ≤ ∏ q : Fin D.n × Fin D.n, ((1 + |(γ.1.1 q.1 q.2 : ℝ)|) ^ 2)⁻¹ := fun _ => by positivity
  refine ⟨2 * Fintype.card (Fin D.n × Fin D.n), (count_in_set (sc_from_ack_two s1.1) _ 9).trans l, _, (summable_of_sum_le n k).mul_left
    ((1 + r * (1 + r) : ℝ) ^ (2 * Fintype.card (Fin D.n × Fin D.n))), ?_, fun y m γ => ?_⟩
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le n k) (by positivity)).trans (by exact_mod_cast (count_in_set (sc_from_ack_two s1.1)
      ((1 + r * (1 + r)) ^ (2 * Fintype.card (Fin D.n × Fin D.n)) * 4 ^ Fintype.card (Fin D.n × Fin D.n)) 9).trans l)
  obtain ⟨p0, p1, -⟩ := p _ (group_action_preserves_subset γ m)
  rw [← mul_assoc, ← mul_pow]
  refine inverse_square_sum_bounds.power_bound_from_absolute_inequality p0.le fun q => ?_
  have a : |(γ.1.1 q.1 q.2 : ℝ)| ≤ r * ((1 + ‖multiplicative_action_instance γ.1 y‖) * (1 + ‖y‖)) := (z y m).2.2 _ (rotation_is_orthogonal γ.2).1 q.1 q.2
  nlinarith [mul_le_mul_of_nonneg_right a p0.le, norm_nonneg y, mul_le_mul_of_nonneg_left (add_le_add p1 (c _ (group_action_preserves_subset γ m)).1)
    (by positivity : 0 ≤ r * (1 + ‖y‖))]
end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.is_homomorphism_on

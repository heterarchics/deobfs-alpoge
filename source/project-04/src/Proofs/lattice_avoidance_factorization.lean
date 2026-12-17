module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

open diophantine_approximation_height_bounds

theorem factorization_from_lattice_avoidance : factorization_implication := by
  intro scalar_point_eq_zero p _ Λ l Y S S' G G' c t s hp hΛ hY hG hG' ht height_one_spectrum_of_maximal
  have h_norm_bound_7 : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → |u.im| ≤ Y + 1 := fun u hu =>
    (Complex.abs_im_le_norm u).trans (hu.trans (by linarith))
  unfold bilinear_combination_of_functions weierstrass_sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 := scalar_point_eq_zero p Λ 0 t (m 0) hp hΛ ht
  have h1 := scalar_point_eq_zero p Λ 1 (t + s) (m 1) hp hΛ height_one_spectrum_of_maximal
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [((hG.2.2 (m 0)).2 t (h_norm_bound_7 t ht)).2 h0,
    ((hG'.2.2 (m 1)).2 (t + s) (h_norm_bound_7 _ height_one_spectrum_of_maximal)).2 h1]
  simp only [Fin.prod_univ_two, period_pair_shifted_point, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

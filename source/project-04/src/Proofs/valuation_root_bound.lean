module
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.mvpoly_aeval_shift
public import Proofs.sup_power_inequality
public import Proofs.valuation_poly_eval_bound
public import Proofs.valuation_root_bound_2

@[expose] public section

namespace valuation_height_bounds_4

open scoped NNReal

theorem valuation_root_bound_main_theorem : valuation_root_bound_valuation_height_bounds_5 := by
  intro K _ v μ₀ e x₀ x Q y he hQ hx hint total_coeff_degree hy
  set r : ℝ≥0 := ⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k) with h_r_def
  have hr1 : r ≤ 1 := sup_power_le_one e _ fun k =>
    (v.map_sub (x k) (x₀ k)).trans (max_le (hx k).2 (hx k).1)
  have ht : ∀ k, v ((x - x₀) k) ≤ r ^ e k := fun k =>
    show v (x k - x₀ k) ≤ r ^ e k from sup_power_inequality e he (fun j => v (x j - x₀ j)) k
  have pm_intertwining_2 : (Q.map (MvPolynomial.eval x)).Monic := hQ.map _
  have h_deriv_degree_le : (Q.map (MvPolynomial.eval x)).natDegree = Q.natDegree := hQ.natDegree_map _
  refine valuation_bound_roots_of_monic_polynomial v _ (r ^ μ₀) y pm_intertwining_2 (fun i hi => ?_) hy
  rw [Polynomial.coeff_map, h_deriv_degree_le, ← pow_mul]
  have h_approx_cond_2 := mvpolynomial_aeval_shift_eval x₀ (x - x₀) (Q.coeff i)
  rw [sub_add_cancel] at h_approx_cond_2
  rw [← h_approx_cond_2]
  refine valuation_polynomial_eval_bound_valuation_height_bounds_5 v e _ r (x - x₀) _ hr1 ht (hint i) ?_
  intro m hm
  rw [mul_comm]
  exact total_coeff_degree i m hm

end valuation_height_bounds_4

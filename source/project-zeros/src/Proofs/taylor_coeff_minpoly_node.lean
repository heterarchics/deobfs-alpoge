module

public import Proofs.node_poly_submodule_lift

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.taylor_coeff_minpoly_node

open Polynomial spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds

variable {k : ℕ} (node : Fin k → ℤ)

def taylor_coeff_xi_pow_j (m : ℕ) (v : Fin k) (j i : ℕ) : ℤ :=
  (taylor (node v) (X ^ i * node_polynomial node ^ j)).coeff m

def chain_module_at_index (s p : ℕ) (v : Fin k) : ℤ :=
  (taylor (node v) (node_polynomial node ^ s)).coeff p

theorem node_polynomial_factorization (v : Fin k) : node_polynomial node = (X - C (node v)) * sigma_plus_vertex node v := by
  unfold node_polynomial sigma_plus_vertex
  exact (Finset.mul_prod_erase Finset.univ (fun w => X - C (node w)) (Finset.mem_univ v)).symm

theorem taylor_minpoly_pow_decomposition (v : Fin k) (s : ℕ) :
    taylor (node v) (node_polynomial node ^ s) = X ^ s * taylor (node v) (sigma_plus_vertex node v) ^ s := by
  rw [taylor_pow, node_polynomial_factorization node v, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    mul_pow]

theorem taylor_coeff_low_degree_vanishes {m j : ℕ} (v : Fin k) (i : ℕ) (h : m < j) : taylor_coeff_xi_pow_j node m v j i = 0 := by
  unfold taylor_coeff_xi_pow_j
  rw [taylor_mul, taylor_minpoly_pow_decomposition, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem taylor_coeff_minpoly_low_degree_vanishes {s p : ℕ} (v : Fin k) (h : p < s) : chain_module_at_index node s p v = 0 := by
  unfold chain_module_at_index
  rw [taylor_minpoly_pow_decomposition, coeff_X_pow_mul', if_neg (by omega)]

theorem taylor_coeff_minpoly_top_degree (v : Fin k) (s : ℕ) :
    chain_module_at_index node s s v = (∏ w ∈ Finset.univ.erase v, (node v - node w)) ^ s := by
  unfold chain_module_at_index
  rw [taylor_minpoly_pow_decomposition, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← taylor_pow,
    taylor_coeff_zero, eval_pow]
  congr 1
  simp [sigma_plus_vertex, eval_prod]

theorem taylor_coeff_minpoly_top_degree_nonzero (hinj : Function.Injective node) (v : Fin k) (s : ℕ) :
    chain_module_at_index node s s v ≠ 0 := by
  rw [taylor_coeff_minpoly_top_degree]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_)
  exact (Finset.ne_of_mem_erase hw) (hinj h).symm

theorem taylor_coeff_convolution_upper (v : Fin k) (m j i s : ℕ) :
    taylor_coeff_xi_pow_j node m v (j + s) i =
      ∑ p ∈ Finset.range (m + 1), chain_module_at_index node s p v * taylor_coeff_xi_pow_j node (m - p) v j i := by
  unfold taylor_coeff_xi_pow_j chain_module_at_index
  rw [show (X ^ i * node_polynomial node ^ (j + s) : ℤ[X]) = node_polynomial node ^ s * (X ^ i * node_polynomial node ^ j) by ring,
    taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem taylor_coeff_convolution_lower (v : Fin k) (m j i s : ℕ) :
    taylor_coeff_xi_pow_j node (m + s) v (j + s) i =
      ∑ q ∈ Finset.range (m + 1), chain_module_at_index node s (s + q) v * taylor_coeff_xi_pow_j node (m - q) v j i := by
  rw [taylor_coeff_convolution_upper, show m + s + 1 = s + (m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun p hp => by rw [taylor_coeff_minpoly_low_degree_vanishes node v (Finset.mem_range.mp hp), zero_mul]),
    zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show m + s - (s + q) = m - q by omega]

end spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.taylor_coeff_minpoly_node

import Proofs.sieve_height_bounds
import Proofs.normed_cone_structure

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

theorem midpoint_distance_bound_alias_sieve_bilinear_intersection_axioms_3 : midpoint_distance_bound_alias_sieve_bilinear_intersection_axioms_2 := by
  intro X _ _ _ y z r e hr hd height_zero_real he
  have three_way_shifted_sum : p_adic_norm_formula y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_expansion_normed_cone_structure, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_left_nnreal, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - p_adic_norm_formula y / 2) * (e ^ 2 / r) := mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - p_adic_norm_formula y), sq_nonneg (e ^ 2 / r)]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

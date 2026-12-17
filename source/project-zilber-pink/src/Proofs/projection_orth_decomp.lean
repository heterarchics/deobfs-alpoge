module

public import Proofs.joint_measure_shifts

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
variable {L : Type*} [valued_complete_lattice L] (hm : lift_sum_formula L = 1)
include hm

theorem step_function_component_is_zero (x : step_function_structure_entropy_decomposition_determinant L) : x.is_rat_of.step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, shift_mean_adds_constant, hm]; ring

theorem valuation_scalar_invariant (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : (x.translate_step c).is_rat_of = x.is_rat_of := by
  simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_add_compose, shift_mean_adds_constant, hm]
  congr 1; ring

theorem valuation_idempotent (x : step_function_structure_entropy_decomposition_determinant L) : x.is_rat_of.is_rat_of = x.is_rat_of := by
  show x.is_rat_of.translate_step (-x.is_rat_of.step_mean) = x.is_rat_of
  rw [step_function_component_is_zero hm, neg_zero, step_zero_eq_self]

theorem constant_step_function_projection_is_zero (c : ℝ) : (const c : step_function_structure_entropy_decomposition_determinant L).is_rat_of = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, mass_const, hm, ← zero_shift_eq_const, step_add_compose,
    show c + -(c * 1) = 0 by ring, step_zero_eq_self]

theorem proj_mul_sub (x y : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion x.is_rat_of y.is_rat_of = fin_sum_inclusion x y - x.step_mean * y.step_mean := by
  simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, mean_shift_linearity, pairing_add_const_left, shift_mean_adds_constant, hm]
  ring

theorem proj_norm_sq_decomp (x : step_function_structure_entropy_decomposition_determinant L) : p_adic_norm_formula x.is_rat_of ^ 2 = p_adic_norm_formula x ^ 2 - x.step_mean ^ 2 := by
  rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, proj_mul_sub hm]; ring

theorem dist_sq_decomposition_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist x y ^ 2 = dist x.is_rat_of y.is_rat_of ^ 2 + (x.step_mean - y.step_mean) ^ 2 := by
  rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, proj_norm_sq_decomp hm, proj_norm_sq_decomp hm, proj_mul_sub hm]; ring

theorem proj_dist_le_dist (x y : step_function_structure_entropy_decomposition_determinant L) : dist x.is_rat_of y.is_rat_of ≤ dist x y := by
  have := dist_sq_decomposition_orthogonal_pair_lattice_steps hm x y
  nlinarith [dist_nonneg (x := x.is_rat_of) (y := y.is_rat_of), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.step_mean - y.step_mean)]

theorem proj_norm_le_dist_const_orthogonal_pair_lattice_steps_3 (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : p_adic_norm_formula x.is_rat_of ≤ dist x (const c) := by
  have h := proj_dist_le_dist hm x (const c)
  rw [constant_step_function_projection_is_zero hm] at h
  exact h

theorem le_R (x : step_function_structure_entropy_decomposition_determinant L) : p_adic_norm_formula x.is_rat_of ≤ p_adic_norm_formula x := by
  have h := proj_norm_le_dist_const_orthogonal_pair_lattice_steps_3 hm x 0
  rw [← zero_shift_eq_const, step_zero_eq_self] at h
  exact h

theorem dist_const_sq_decomposition_orthogonal_pair_lattice_steps_3 (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    dist x (const c) ^ 2 = p_adic_norm_formula x.is_rat_of ^ 2 + (x.step_mean - c) ^ 2 := by
  rw [dist_sq_decomposition_orthogonal_pair_lattice_steps hm, constant_step_function_projection_is_zero hm, mass_const, hm, mul_one]
  rfl

theorem mid_proj_norm_sq_bound (x y : step_function_structure_entropy_decomposition_determinant L) :
    p_adic_norm_formula (mid x y).is_rat_of ^ 2 ≤ (p_adic_norm_formula x.is_rat_of ^ 2 + p_adic_norm_formula y.is_rat_of ^ 2) / 2 - dist x.is_rat_of y.is_rat_of ^ 2 / 4 := by
  have h := midpoint_distance_upper_bound_convex_geometry_busemann x y (const ((x.step_mean + y.step_mean) / 2))
  rw [dist_comm _ x, dist_comm _ y, dist_comm _ (mid x y), dist_const_sq_decomposition_orthogonal_pair_lattice_steps_3 hm, dist_const_sq_decomposition_orthogonal_pair_lattice_steps_3 hm,
    dist_const_sq_decomposition_orthogonal_pair_lattice_steps_3 hm, dist_sq_decomposition_orthogonal_pair_lattice_steps hm x y] at h
  nlinarith [sq_nonneg ((mid x y).step_mean - (x.step_mean + y.step_mean) / 2)]

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant

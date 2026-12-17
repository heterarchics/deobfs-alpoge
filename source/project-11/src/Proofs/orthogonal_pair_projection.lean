module

public import Proofs.shift_measure_integrability

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
variable {L : Type*} [valued_complete_lattice L] (hm : top_val L = 1)
include hm

theorem vanishes_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) : x.shift_by_neg_mean.step_mean = 0 := by rw [shift_by_neg_mean, mass_add_const, hm]; ring

theorem invariant_under_scaling_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : (x.bounded_shift c).shift_by_neg_mean = x.shift_by_neg_mean := by
  rw [shift_by_neg_mean, shift_by_neg_mean, shift_add_compose_orthogonal_pair_lattice_steps, mass_add_const, hm]; congr 1; ring

theorem projection_idempotent_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) : x.shift_by_neg_mean.shift_by_neg_mean = x.shift_by_neg_mean := invariant_under_scaling_orthogonal_pair_lattice_steps hm x _

theorem const_projection_zero (c : ℝ) : (const c : step_function_structure_entropy_decomposition_determinant L).shift_by_neg_mean = 0 := by
  rw [← zero_add_const_eq_const, invariant_under_scaling_orthogonal_pair_lattice_steps hm, shift_by_neg_mean, mass_zero, neg_zero, shift_zero_eq_id_orthogonal_pair_lattice_steps]

theorem proj_bilinear_subtraction (x y : step_function_structure_entropy_decomposition_determinant L) : inner_product_form x.shift_by_neg_mean y.shift_by_neg_mean = inner_product_form x y - x.step_mean * y.step_mean := by
  rw [show y.shift_by_neg_mean = y.bounded_shift (-y.step_mean) from rfl, pairing_add_const_left, vanishes_orthogonal_pair_lattice_steps hm, shift_by_neg_mean, pairing_add_const_right]; ring

theorem proj_norm_sq_decomposition (x : step_function_structure_entropy_decomposition_determinant L) : norm_from_origin x.shift_by_neg_mean ^ 2 = norm_from_origin x ^ 2 - x.step_mean ^ 2 := by
  rw [← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, proj_bilinear_subtraction hm, sq]

theorem dist_sq_projection_decomposition (x y : step_function_structure_entropy_decomposition_determinant L) : dist x y ^ 2 = dist x.shift_by_neg_mean y.shift_by_neg_mean ^ 2 + (x.step_mean - y.step_mean) ^ 2 := by
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, proj_norm_sq_decomposition hm, proj_norm_sq_decomposition hm, proj_bilinear_subtraction hm]; ring

theorem proj_distance_le_distance (x y : step_function_structure_entropy_decomposition_determinant L) : dist x.shift_by_neg_mean y.shift_by_neg_mean ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_projection_decomposition hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem proj_norm_le_dist_const_orthogonal_pair_lattice_steps_2 (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : norm_from_origin x.shift_by_neg_mean ≤ dist x (const c) := by
  have := proj_distance_le_distance hm x (const c)
  rwa [const_projection_zero hm] at this

theorem proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (x : step_function_structure_entropy_decomposition_determinant L) : norm_from_origin x.shift_by_neg_mean ≤ norm_from_origin x := proj_norm_le_dist_const_orthogonal_pair_lattice_steps_2 hm x 0

theorem dist_const_sq_decomposition_orthogonal_pair_lattice_steps_2 (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : dist x (const c) ^ 2 = norm_from_origin x.shift_by_neg_mean ^ 2 + (x.step_mean - c) ^ 2 := by
  rw [dist_sq_projection_decomposition hm, const_projection_zero hm, mass_const, hm, mul_one, norm_from_origin]

theorem midpoint_proj_norm_bound (x y : step_function_structure_entropy_decomposition_determinant L) :
    norm_from_origin (mid x y).shift_by_neg_mean ^ 2 ≤ (norm_from_origin x.shift_by_neg_mean ^ 2 + norm_from_origin y.shift_by_neg_mean ^ 2) / 2 - dist x.shift_by_neg_mean y.shift_by_neg_mean ^ 2 / 4 := by
  have cn := convex_combination_distance_bound_convex_geometry_busemann_2 x y (const ((x.step_mean + y.step_mean) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, dist_const_sq_decomposition_orthogonal_pair_lattice_steps_2 hm, dist_const_sq_decomposition_orthogonal_pair_lattice_steps_2 hm, dist_const_sq_decomposition_orthogonal_pair_lattice_steps_2 hm,
    dist_sq_projection_decomposition hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((is_isometric_embedding_convex_comb x y (1 / 2)).step_mean - (x.step_mean + y.step_mean) / 2)]

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant

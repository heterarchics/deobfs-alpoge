module

public import Proofs.distance_zero_relation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

namespace normed_smul_metric_space
variable {X Y : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
open katet_metric_space

theorem distance_to_midpoint_halved (z x y : X) : inner_product_form z (mid x y) = inner_product_form z (x ⊞₂ y) / 2 := by
  rw [mid_eq_half_smul_midpoint, bregman_smul_right]; push_cast; ring

theorem midpoint_squared_distance_identity (x y : X) : norm_from_origin (mid x y) ^ 2 = (norm_from_origin x ^ 2 + norm_from_origin y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [mid_eq_half_smul_midpoint, norm_smul_normed_cone_structure, mul_pow, norm_add_sq_x, dist_sq_formula_geodesic_square_embedding]; push_cast; ring

theorem translation_isometry {z x y : X} (e : inner_product_form z (x ⊞₂ y) = inner_product_form z x + inner_product_form z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have sup_icIci_family : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (is_isometric_embedding_convex_comb x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, dist_sq_formula_geodesic_square_embedding z, distance_to_midpoint_halved, midpoint_squared_distance_identity, e, dist_sq_formula_geodesic_square_embedding z x, dist_sq_formula_geodesic_square_embedding z y]; ring
  have flat := stewart_two_point_distance_formula (by norm_num) cn sup_icIci_family sup_icIci_family
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [add2_comm x, add2_comm y, box, box, dist_smul_eq_smul_dist_normed_cone_structure, mul_pow, mid, mid, flat]
  push_cast; ring

end normed_smul_metric_space

end entropy_decomposition_determinant

module

public import Proofs.normed_cone_structure_2

@[expose] public section

noncomputable section
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]

theorem pairing_lipschitz_bound_approximation_bounds_and_height_estimates (x x' z : X) : |inner_product_form x z - inner_product_form x' z| ≤ dist x x' * (norm_from_origin x + norm_from_origin x' + norm_from_origin z) := by
  have ha : 0 ≤ dist x 0 := dist_nonneg
  have hb : 0 ≤ dist x' 0 := dist_nonneg
  have hd : 0 ≤ dist x x' := dist_nonneg
  have he : dist x z ≤ dist x 0 + dist z 0 := (dist_triangle x 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have hf : dist x' z ≤ dist x' 0 + dist z 0 := (dist_triangle x' 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have ceiling_quotient_formula : |dist x 0 ^ 2 - dist x' 0 ^ 2| ≤ dist x x' * (dist x 0 + dist x' 0) := by
    rw [show dist x 0 ^ 2 - dist x' 0 ^ 2 = (dist x 0 - dist x' 0) * (dist x 0 + dist x' 0) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' 0) (add_nonneg ha hb)
  have degree_formula_local_embedding_approximation : |dist x z ^ 2 - dist x' z ^ 2| ≤ dist x x' * (dist x z + dist x' z) := by
    rw [show dist x z ^ 2 - dist x' z ^ 2 = (dist x z - dist x' z) * (dist x z + dist x' z) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' z) (add_nonneg dist_nonneg dist_nonneg)
  have hsplit : inner_product_form x z - inner_product_form x' z = ((dist x 0 ^ 2 - dist x' 0 ^ 2) - (dist x z ^ 2 - dist x' z ^ 2)) / 2 := by
    simp only [inner_product_form, norm_from_origin]; ring
  obtain ⟨h_abs_le, h_abs_le_3⟩ := abs_le.mp ceiling_quotient_formula
  obtain ⟨h_degree_bound_42, h_degree_bound_26⟩ := abs_le.mp degree_formula_local_embedding_approximation
  have m1 := mul_le_mul_of_nonneg_left he hd
  have double_poly_map := mul_le_mul_of_nonneg_left hf hd
  rw [hsplit, abs_le]
  simp only [norm_from_origin]
  constructor <;> nlinarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates

end

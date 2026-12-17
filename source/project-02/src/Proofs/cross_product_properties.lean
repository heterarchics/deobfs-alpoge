module

public import Proofs.diagram_eval_lipschitz
public import Proofs.energy_interpolation_inequality

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem cross_product_as_determinant (x y z : M.F) : triangular_map p x y z = mackey_prime_characteristic p (projective_three_points K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (projective_three_points K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, projective_three_points]
  rw [triangular_map, mackey_prime_characteristic, nodes]
  refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v frame_derivative_formula => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ frame_derivative_formula)
  rw [injective_of_embedding.extend_apply]
  fin_cases i <;> simp [projective_three_points]

theorem cross_product_norm_invariance (hM : M.top_val = 1) (x y z : M.F) (s : OnePoint K) :
    normed_smul_metric_space.norm_from_origin (mackey_prime_characteristic p (projective_three_points K) ![x, y, z] s) = normed_smul_metric_space.norm_from_origin (triangular_map p x y z) := by
  rw [cross_product_as_determinant, weight_independent_of_point hM p injective_of_embedding _ s]

theorem cross_product_scalar_compatibility (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (x y z : W.M.F) : g • triangular_map p x y z = triangular_map p (g • x) (g • y) (g • z) := by
  rw [cross_product_as_determinant, cross_product_as_determinant, scalar_mul_commutes_measure_minkowski_constructions_2 p W g injective_of_embedding]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem cross_product_zero_transform_algebra_and_cross_product : triangular_map p (0 : M.F) 0 0 = 0 := by
  simp only [triangular_map, ite_self, agg_zero_eq_zero]

theorem cross_product_parallel_shift {n n' x y z : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hx : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' x) (hy : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' y)
    (hz : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' z) (a b c : ℝ≥0) :
    triangular_map p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = triangular_map p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := shift_linearity_of_construction p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [triangular_map, triangular_map]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem cross_product_pairwise_sum_identity {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₁ y₁) (o₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₂ y₂) (tolerance_epsilon : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₃ y₃)
    (h_orthogonal_all_levels : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x₂ y₂ x₁) (h_orthogonal_x3 : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x₃ y₃ x₁) (h_orth_x3y3x2 : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x₃ y₃ x₂) :
    triangular_map p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n' → step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' 0 := fun h => h.mirror_eq_alternate_char.2 (dist_relation_zero _ _)
  have e₁ := cross_product_parallel_shift p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := cross_product_parallel_shift p o₂ h_orthogonal_all_levels (zero o₂) h_orthogonal_all_levels 0 1 1
  have e₃ := cross_product_parallel_shift p tolerance_epsilon h_orthogonal_x3 h_orth_x3y3x2 (tolerance_epsilon.mirror_add h_orthogonal_x3 h_orth_x3y3x2) 1 1 0
  simp only [one_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right, midpoint_zero_left, cross_product_zero_transform_algebra_and_cross_product, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem cross_product_norm_squared_orthogonal {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₁ y₁) (o₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₂ y₂) (tolerance_epsilon : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₃ y₃)
    (h_orthogonal_all_levels : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x₂ y₂ x₁) (h_orthogonal_x3 : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x₃ y₃ x₁) (h_orth_x3y3x2 : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x₃ y₃ x₂)
    (i₁₂ : normed_smul_metric_space.inner_product_form x₁ x₂ = 0) (h_inner_x3_x1 : normed_smul_metric_space.inner_product_form x₃ x₁ = 0) (h_orthogonal_5 : normed_smul_metric_space.inner_product_form x₃ x₂ = 0) :
    normed_smul_metric_space.norm_from_origin (triangular_map p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (normed_smul_metric_space.norm_from_origin x₁ ^ 2 + normed_smul_metric_space.norm_from_origin x₂ ^ 2 + normed_smul_metric_space.norm_from_origin x₃ ^ 2) := by
  rw [cross_product_pairwise_sum_identity p o₁ o₂ tolerance_epsilon h_orthogonal_all_levels h_orthogonal_x3 h_orth_x3y3x2, ← smul_sup_x, ← smul_sup_x, norm_smul_normed_cone_structure, mul_pow, norm_add_sq_x, norm_add_sq_x,
    normed_smul_metric_space.dist_symm_normed_cone_structure _ x₃, tolerance_epsilon.norm_add_distrib h_orthogonal_x3 h_orth_x3y3x2, i₁₂, h_inner_x3_x1, h_orthogonal_5]
  push_cast
  ring

end entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence

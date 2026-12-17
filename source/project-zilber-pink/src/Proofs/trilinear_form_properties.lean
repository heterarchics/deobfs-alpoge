module
public import Proofs.diagram_data_mackey
public import Proofs.trilinear_energy_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
export _root_.entropy_decomposition_determinant.measure_minkowski_constructions (three_way_shifted_sum)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem trilinear_form_equals_bilinear_at_infinity (x y z : M.F) : three_way_shifted_sum p x y z = mackey_prime_characteristic p (projective_three_points K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (projective_three_points K) =
      {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    ext v
    simp [projective_three_points, Fin.exists_fin_succ, eq_comm]
  unfold three_way_shifted_sum mackey_prime_characteristic
  convert (sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_).symm using 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
  have e := fun i => injective_of_embedding.extend_apply (f := projective_three_points K) ![x, y, z] (0 : OnePoint K → M.F) i
  rcases boolean_component_weight with rfl | rfl | rfl
  · simpa [projective_three_points] using e 0
  · simpa [projective_three_points] using e 1
  · simpa [projective_three_points] using e 2

theorem norm_preservation_under_evaluation (hM : M.lift_sum_formula = 1) (x y z : M.F) (s : OnePoint K) :
    normed_smul_metric_space.p_adic_norm_formula (mackey_prime_characteristic p (projective_three_points K) ![x, y, z] s) = normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum p x y z) := by
  rw [trilinear_form_equals_bilinear_at_infinity]
  exact weight_independent_of_point hM p injective_of_embedding _ s _

theorem trilinear_form_scalar_compatibility (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (x y z : W.M.F) : g • three_way_shifted_sum p x y z = three_way_shifted_sum p (g • x) (g • y) (g • z) := by
  rw [trilinear_form_equals_bilinear_at_infinity, trilinear_form_equals_bilinear_at_infinity, equivariant_map_commutes_with_smul_measure_minkowski_constructions p W g injective_of_embedding]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem trilinear_form_vanishes_at_zero : three_way_shifted_sum p (0 : M.F) 0 0 = 0 := by
  unfold three_way_shifted_sum
  simp only [ite_self]
  exact P_at_zero_equals_zero p _ _

theorem trilinear_form_translation_rule {n n' x y z : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y)
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z) (a b c : ℝ≥0) :
    three_way_shifted_sum p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = three_way_shifted_sum p x y z ⊞₂ (a + b + c) • n := by
  classical
  unfold three_way_shifted_sum
  let w : OnePoint K → ℝ≥0 := fun v =>
    if v = ((0 : K) : OnePoint K) then a else if v = ((1 : K) : OnePoint K) then b else c
  have select_by_onepoint := sum_add_smul_eq p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = ((0 : K) : OnePoint K) then x else if v = ((1 : K) : OnePoint K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) w
  have sum :
      ∑ v ∈ {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}, w v = a + b + c := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp [w, add_assoc]
  rw [sum] at select_by_onepoint
  rw [← select_by_onepoint]
  congr 1
  funext v
  simp only [w]
  split_ifs <;> rfl

omit [Infinite K] in
private theorem zero_satisfies_order_relation {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' 0 := h.witness_equivalence_under_condition.2 (relation_at_zero n n')

theorem trilinear_form_pairwise_sum_identity {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₁ y₁) (o₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₂ y₂) (tolerance_epsilon : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₃ y₃)
    (h_orthogonal_all_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x₂ y₂ x₁) (h_orthogonal_x3 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x₃ y₃ x₁) (h_orth_x3y3x2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x₃ y₃ x₂) :
    three_way_shifted_sum p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have k₃ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x₃ y₃ (x₁ ⊞₂ x₂) :=
    tolerance_epsilon.witness_equivalence_under_condition.2 (valid_params_probabilistic_independence_bounds.box tolerance_epsilon (tolerance_epsilon.witness_equivalence_under_condition.1 h_orthogonal_x3) (tolerance_epsilon.witness_equivalence_under_condition.1 h_orth_x3y3x2))
  have s₃ := trilinear_form_translation_rule p tolerance_epsilon h_orthogonal_x3 h_orth_x3y3x2 k₃ 1 1 0
  have s₂ := trilinear_form_translation_rule p o₂ h_orthogonal_all_levels (zero_satisfies_order_relation o₂) h_orthogonal_all_levels 0 1 1
  have s₁ := trilinear_form_translation_rule p o₁ (zero_satisfies_order_relation o₁) (zero_satisfies_order_relation o₁) (zero_satisfies_order_relation o₁) 1 0 1
  simp only [one_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right, midpoint_zero_left, trilinear_form_vanishes_at_zero, add_zero, zero_add] at s₁ s₂ s₃
  rw [s₃, s₂, s₁, one_add_one_eq_two]

theorem norm_squared_pairwise_sum_identity {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₁ y₁) (o₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₂ y₂) (tolerance_epsilon : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x₃ y₃)
    (h_orthogonal_all_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x₂ y₂ x₁) (h_orthogonal_x3 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x₃ y₃ x₁) (h_orth_x3y3x2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x₃ y₃ x₂)
    (i₁₂ : normed_smul_metric_space.fin_sum_inclusion x₁ x₂ = 0) (h_inner_x3_x1 : normed_smul_metric_space.fin_sum_inclusion x₃ x₁ = 0) (h_orthogonal_4 : normed_smul_metric_space.fin_sum_inclusion x₃ x₂ = 0) :
    normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (normed_smul_metric_space.p_adic_norm_formula x₁ ^ 2 + normed_smul_metric_space.p_adic_norm_formula x₂ ^ 2 + normed_smul_metric_space.p_adic_norm_formula x₃ ^ 2) := by
  rw [trilinear_form_pairwise_sum_identity p o₁ o₂ tolerance_epsilon h_orthogonal_all_levels h_orthogonal_x3 h_orth_x3y3x2]
  have e : normed_smul_metric_space.fin_sum_inclusion x₃ ((2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂) = 0 := by
    rw [valid_params_probabilistic_independence_bounds.bilinear_addition_formula tolerance_epsilon ((tolerance_epsilon.witness_equivalence_under_condition.1 h_orthogonal_x3).smul 2) ((tolerance_epsilon.witness_equivalence_under_condition.1 h_orth_x3y3x2).smul 2),
      inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, h_inner_x3_x1, h_orthogonal_4]
    simp
  rw [norm_sq_expansion, norm_sq_expansion, hermitian_trace_form_symmetric _ ((2 : ℝ≥0) • x₃), inner_smul_left_nnreal 2 x₃, e, bracket_group_invariant, i₁₂,
    norm_smul_nnreal, norm_smul_nnreal, norm_smul_nnreal]
  push_cast
  ring

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence

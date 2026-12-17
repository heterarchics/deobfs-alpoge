module

public import Proofs.graded_ring_sl2_structure
public import Proofs.stabilizer_subalgebra

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem infinity_matrix_representation : (one_point_to_sl2 (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem affine_point_matrix_representation (a : K) : (one_point_to_sl2 (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem infinity_maps_to_weyl_element : one_point_to_sl2 (K := K) OnePoint.infty = weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1 := by
  refine Subtype.ext ?_
  simp only [infinity_matrix_representation, weyl_element, Matrix.SpecialLinearGroup.coe_mul]
  simp [special_linear_group_lower_triangular, upper_unipotent_probabilistic_independence_bounds]

theorem sl2f_column_one_zero_after_normalization (g : SpecialLinearGroup (Fin 2) K) : ((one_point_to_sl2 (boltzmann_factor (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  unfold boltzmann_factor
  split_ifs with h <;>
    simp [infinity_matrix_representation, affine_point_matrix_representation, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem sl2f_transitivity_of_one_point {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, boltzmann_factor (g 0 0) (g 1 0) = s ∧ boltzmann_factor (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [boltzmann_factor], by simp [boltzmann_factor]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨special_linear_group_lower_triangular a, by simp [boltzmann_factor, special_linear_group_lower_triangular], by simp [boltzmann_factor, special_linear_group_lower_triangular]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], ?_⟩, by simp [boltzmann_factor], ?_⟩
      · rw [det_fin_two_of]
        field_simp
      · simp [boltzmann_factor, hab, mul_right_comm _ b]

theorem group_action_fixes_zero_probabilistic_independence_bounds (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) : unit_action_on_F u (0 : M.F) = 0 := stab_implies_fixed_probabilistic_independence_bounds_2 fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs
  exacts [Stab.top _, Stab.app_bot _]

theorem group_action_preserves_stabilized_sub {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ} {T : M.Sub Unit} (h : Stab u.1 T) : unit_action_on_F u (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T :=
  stab_implies_fixed_probabilistic_independence_bounds_2 fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
    split_ifs
    exacts [Stab.top _, h, Stab.app_bot _]

theorem group_action_preserves_relation_probabilistic_independence_bounds_2 (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (unit_action_on_F u x) (unit_action_on_F u x') := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← unit_action_add, h, group_action_fixes_zero_probabilistic_independence_bounds]

theorem group_action_preserves_relation_with_subspace {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' T) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (unit_action_on_F u x) (unit_action_on_F u x') T := by
  rwa [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, ← group_action_preserves_stabilized_sub hT, unit_action_preserves_metric, unit_action_preserves_metric]
end entropy_decomposition_determinant.probabilistic_independence_bounds

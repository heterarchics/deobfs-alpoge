module
public import Proofs.sl2_filtered_module
public import Proofs.valuation_stabilizer_algebra

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem infinity_matrix_representation : (sl2f_of_one_point (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem affine_point_matrix_representation (a : K) : (sl2f_of_one_point (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem infinity_cocycle_value : sl2f_of_one_point (K := K) OnePoint.infty = weyl_element special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1 := by
  apply Subtype.ext
  rw [infinity_matrix_representation]
  change _ = (special_linear_group_lower_triangular (1 : K)).1 * (upper_unipotent_probabilistic_independence_bounds (-1⁻¹ : K)).1 * (special_linear_group_lower_triangular (1 : K)).1
  simp [special_linear_group_lower_triangular, upper_unipotent_probabilistic_independence_bounds]

theorem cocycle_lower_left_vanishes (g : SpecialLinearGroup (Fin 2) K) : ((sl2f_of_one_point (growth_factor_growth_sequence_moments (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  by_cases h : g 0 0 = 0
  · rw [show growth_factor_growth_sequence_moments (g 0 0) (g 1 0) = OnePoint.infty by simp [growth_factor_growth_sequence_moments, h]]
    simp [infinity_matrix_representation, adjugate_fin_two, Matrix.mul_apply, h]
  · rw [show growth_factor_growth_sequence_moments (g 0 0) (g 1 0) = ((g 1 0 / g 0 0 : K) : OnePoint K) by simp [growth_factor_growth_sequence_moments, h]]
    simp [affine_point_matrix_representation, adjugate_fin_two, Matrix.mul_apply]
    field_simp
    ring

theorem sl2_transitivity_on_points {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, growth_factor_growth_sequence_moments (g 0 0) (g 1 0) = s ∧ growth_factor_growth_sequence_moments (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b =>
      exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [growth_factor_growth_sequence_moments], by simp [growth_factor_growth_sequence_moments]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨special_linear_group_lower_triangular a, by simp [growth_factor_growth_sequence_moments, special_linear_group_lower_triangular], by simp [growth_factor_growth_sequence_moments, special_linear_group_lower_triangular]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], by simp [det_fin_two]; field_simp⟩, ?_, ?_⟩
      · simp [growth_factor_growth_sequence_moments]
      · simp [growth_factor_growth_sequence_moments, hab]
        field_simp

theorem unitary_fixes_zero (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) : unit_action_on_F u (0 : M.F) = 0 := finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _

theorem unitary_fixes_stabilized_submodule {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} {T : M.Sub Unit} (h : Stab u.1 T) : unit_action_on_F u (step_function_structure_entropy_decomposition_determinant.lift_equiv T) = step_function_structure_entropy_decomposition_determinant.lift_equiv T :=
  stab_implies_fixed_probabilistic_independence_bounds_4 fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value]
    split_ifs
    exacts [le_top, h, (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot _).le]

theorem unitary_preserves_relation (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (unit_action_on_F u x) (unit_action_on_F u x') := by
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair at h ⊢
  rw [← equiv_add_compat_probabilistic_independence_bounds, h, unitary_fixes_zero]

theorem unitary_preserves_stabilized_relation {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' T) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (unit_action_on_F u x) (unit_action_on_F u x') T := by
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level at h ⊢
  rw [← unitary_fixes_stabilized_submodule hT, equiv_preserves_metric, equiv_preserves_metric]
  exact h
end entropy_decomposition_determinant.probabilistic_independence_bounds

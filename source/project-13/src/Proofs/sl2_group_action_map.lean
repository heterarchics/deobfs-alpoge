module

public import Proofs.graded_ring_sl2_structure
public import Proofs.submodule_morphism_bounds
import Proofs.indexed_submodule_torus
import Proofs.tower_element_sup_norm
import Proofs.lifted_idempotent_stabilizer
import Proofs.sl2_action_one_point

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

omit [Infinite K] in
theorem graded_ring_structure_probabilistic_independence_bounds.exists_extension_of_finite_sub (S : graded_ring_structure_probabilistic_independence_bounds M) : ∃ S' : sl2_compatible_structure M, S'.tograded_ring_structure_probabilistic_independence_bounds = S := by
  obtain ⟨ρ, hu, boolean_component_weight, ht⟩ := S.Lp_has_measurable_rep
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (boolean_component_weight β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem graded_ring_structure_probabilistic_independence_bounds.finite_sub_has_small_neighborhood (S : graded_ring_structure_probabilistic_independence_bounds M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ), S.filter_structure_shift_lift_convexity O ∧
    finite_strict_complete_distance.log_cubed_bound O ≤ ε ∧ S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup n ≤ O ∧ S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.norm_tends_to_zero hε
  exact ⟨S.tail_sum_nnreal N, N, S.is_nonzero N, hN, S.tower_le_torus_unit_group_action_2 N, S.tower_neg_le_torus_unit_group_action_2 N⟩
namespace sl2_compatible_structure
variable (S : sl2_compatible_structure M)
omit [Infinite K]
theorem stabilizer_of_group_action {T : M.Sub Unit} (h : S.filter_structure_shift_lift_convexity T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (special_linear_group_lower_triangular (A := K)) ∪ Set.range upper_unipotent_probabilistic_independence_bounds) :=
    sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_2 (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.h_rho_lower_tri α ▸ h.stabilizer_of_unit_action α
    · exact S.upper_unipotent_action_eq β ▸ h.stab_v_implies_stab_Sv β
  | one => simpa using Stab.one_2 T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.mem_inv_x
theorem map_of_zero : S.one_point_to_flag (0 : K) = S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper :=
  stab_implies_fixed_probabilistic_independence_bounds_2 fun _ => ((S.h_rho_lower_tri 0).trans S.positive_sign_instance.additive_pair_u_zero).symm ▸ Stab.one_2 _
theorem map_of_infinity : S.one_point_to_flag OnePoint.infty = S.toorthogonal_decomposition_probabilistic_independence_bounds.w' := by
  have hu : ∀ α, S.ρ (special_linear_group_lower_triangular α) = S.psi_alpha α := fun α => Units.ext (S.h_rho_lower_tri α)
  have boolean_component_weight : ∀ β, S.ρ (upper_unipotent_probabilistic_independence_bounds β) = S.psi_beta β := fun β => Units.ext (S.upper_unipotent_action_eq β)
  have e : S.ρ (one_point_to_sl2 OnePoint.infty) = weyl_element S.psi_alpha S.psi_beta 1 := by simp only [infinity_maps_to_weyl_element, weyl_element, map_mul, hu, boolean_component_weight]
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [one_point_to_flag, unit_action_step_eq_mul, e]
  exact congrFun (S.torus_swaps_w0_to_w1 one_ne_zero) _
theorem map_of_one_step_formula (a : ℝ) : (S.one_point_to_flag (1 : K)).step a = (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup ⌈a - 1 / 2⌉).map_algEndo (S.u 1) := by
  rw [one_point_to_flag, unit_action_step_eq_mul, ← S.h_rho_lower_tri]
  rfl
theorem group_action_equivariance_special_linear_group_action (g : SpecialLinearGroup (Fin 2) K) : unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper = S.one_point_to_flag (slope_to_one_point (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := sl2_upper_triangular_decomposition_probabilistic_independence_bounds_2 _ (sl2f_column_one_zero_after_normalization g)
  have fix : unit_action_on_F (S.ρ (diagonal_unit t * upper_unipotent_probabilistic_independence_bounds β)) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper = S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper := stab_implies_fixed_probabilistic_independence_bounds_2 fun a => by
    rw [map_mul, Units.val_mul, S.diag_unit_action, S.upper_unipotent_action_eq]
    exact (S.toorthogonal_decomposition_probabilistic_independence_bounds.stab_of _ _).mul ((S.v_beta_in β).stab_u _)
  rw [one_point_to_flag, ← congrArg (unit_action_on_F (S.ρ (one_point_to_sl2 _))) fix, ← unit_action_mul, ← map_mul, ← e, mul_inv_cancel_left]
private theorem geodesic_point_bound {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.one_point_to_flag s = unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper ∧ S.one_point_to_flag s' = unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.w' := by
  obtain ⟨g, rfl, rfl⟩ := sl2f_transitivity_of_one_point h
  refine ⟨g, (S.group_action_equivariance_special_linear_group_action g).symm, ?_⟩
  have e := S.group_action_equivariance_special_linear_group_action (g * one_point_to_sl2 OnePoint.infty)
  rw [map_mul, unit_action_mul, ← one_point_to_flag, S.map_of_infinity] at e
  simpa [infinity_matrix_representation, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem distinct_points_have_distinct_images {s s' : OnePoint K} (h : s ≠ s') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.one_point_to_flag s) (S.one_point_to_flag s') := by
  obtain ⟨g, e, e'⟩ := S.geodesic_point_bound h
  rw [e, e']
  exact group_action_preserves_relation_probabilistic_independence_bounds_2 _ S.toorthogonal_decomposition_probabilistic_independence_bounds.filtration_pair_exists
theorem distinct_points_separated {T : M.Sub Unit} (hT : S.filter_structure_shift_lift_convexity T) {s s' : OnePoint K} (h : s ≠ s') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (S.one_point_to_flag s) (S.one_point_to_flag s') T := by
  obtain ⟨g, e, e'⟩ := S.geodesic_point_bound h
  rw [e, e']
  exact group_action_preserves_relation_with_subspace (S.stabilizer_of_group_action hT g) ((S.toorthogonal_decomposition_probabilistic_independence_bounds.stab_iff_stabilizes_all_pi T).2 hT.1)
theorem tower_extension_existence_special_linear_group_action {O : M.Sub Unit} (hO : S.filter_structure_shift_lift_convexity O) {n : ℕ} (h₁ : S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup n ≤ O) (h₂ : S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-n) ≤ O) :
    ∃ S' : sl2_compatible_structure (product_matroid ⊤ O le_top), S'.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 n ∧ (∀ s, S'.one_point_to_flag s = step_projection ⊤ O le_top (S.one_point_to_flag s)) ∧
      ∀ T, S.filter_structure_shift_lift_convexity T → S'.filter_structure_shift_lift_convexity (project_x ⊤ O le_top Unit T) :=
  ⟨S.scaled_difference hO (S.stabilizer_of_group_action hO), S.toorthogonal_decomposition_probabilistic_independence_bounds.lifted_property hO.1 h₁ h₂, S.restrict_commutes_with_map hO _, fun _ => hO.scaled_difference⟩
end sl2_compatible_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds

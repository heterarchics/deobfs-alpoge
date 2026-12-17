module

public import Proofs.lattice_eval_norm_properties

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space

theorem normed_smul_metric_space.exists_kkt_set_metric {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {J : Type*} {x x' : J → X}
    (H_dominates_image : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, sieve_parameter_conditions (x i) (x' i) (x j) ∧ sieve_parameter_conditions (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, convex_hull_like_set 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, sieve_parameter_conditions (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, sieve_parameter_conditions (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → sieve_parameter_conditions y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, infop_zero_right 0, fun j => dist_relation_zero _ _, fun j => dist_relation_zero _ _, fun z _ => by simp [sieve_parameter_conditions]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', dist_zero_scalar_mul h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).subrelation_scalar_mult a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', quadratic_form_bound_diagonal_condition⟩
    obtain ⟨h₁, h₂⟩ := box_product_relation k h (quadratic_form_bound_diagonal_condition y hy) (quadratic_form_bound_diagonal_condition y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => sieve_parameter_conditions.box (H_dominates_image j) (hy j) (hw j), fun j => sieve_parameter_conditions.box (H_dominates_image j) (hy' j) (hw' j),
      fun z h => h₂ z (quadratic_form_bound_diagonal_condition z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact sieve_parameter_conditions.norm_add_distrib h (hz y hy) (hz w hw)
  · exact ⟨x' j, H_dominates_image j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (add2_comm _ _).trans (H_dominates_image j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality.exists_kkt_set_with_orthogonality {L : Type*} [valued_complete_lattice L] {J : Type} {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') :
    ∃ 𝒦 : Set (step_function_structure_entropy_decomposition_determinant L), convex_hull_like_set 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := normed_smul_metric_space.exists_kkt_set_metric (x := x) (x' := x') h.H_dominates_image fun i j =>
    ⟨((h.H_dominates_image i).step_decomposition_iff _).1 (h.lift_preserves i j).1, ((h.H_dominates_image i).step_decomposition_iff _).1 (h.lift_preserves i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.H_dominates_image j).step_decomposition_iff y).2 (h₃ j y hy)⟩

end entropy_decomposition_determinant

module

public import Proofs.lattice_eval_orthogonal

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {J : Type*} {x x' : J → X}

private def common_eigenspace_of_embedding (x x' : J → X) (z : X) : Prop := ∀ j, valid_params_probabilistic_independence_bounds (x j) (x' j) z

private def span_membership_set (x x' : J → X) : Set X :=
  {y | ∃ y', y ⊞₂ y' = 0 ∧ common_eigenspace_of_embedding x x' y ∧ common_eigenspace_of_embedding x x' y' ∧ ∀ z, common_eigenspace_of_embedding x x' z → valid_params_probabilistic_independence_bounds y y' z}

private theorem parallel_set_nonempty (weight_inverse_exists : ∀ j, x j ⊞₂ x' j = 0) : convex_hull_like_set (span_membership_set x x') where
  zero := ⟨0, op_zero_right 0, fun _ => relation_at_zero _ _, fun _ => relation_at_zero _ _, fun z _ => by simp [valid_params_probabilistic_independence_bounds]⟩
  smul c _ := fun ⟨a', o, preserves_mem, ka', hp⟩ => ⟨c • a', antipodal_smul o c, fun j => (preserves_mem j).smul c,
    fun j => (ka' j).smul c, fun z hz => (hp z hz).relation_smul_left c⟩
  box a := by
    rintro ⟨a', o, preserves_mem, ka', hp⟩ b ⟨b', o', bound_composed, kb', hq⟩
    obtain ⟨e, embed_extended_into_augmented⟩ := relation_pair_compatibility o' o (hq a preserves_mem) (hq a' ka')
    exact ⟨a' ⊞₂ b', e, fun j => valid_params_probabilistic_independence_bounds.box (weight_inverse_exists j) (preserves_mem j) (bound_composed j),
      fun j => valid_params_probabilistic_independence_bounds.box (weight_inverse_exists j) (ka' j) (kb' j), fun z hz => embed_extended_into_augmented z (hq z hz) (hp z hz)⟩
  add a ha b := by
    rintro ⟨b', o, -, -, hq⟩ z hz
    exact valid_params_probabilistic_independence_bounds.additive_pairing o (hq a ha.choose_spec.2.1) (hq z hz.choose_spec.2.1)

end Cone

theorem normed_smul_metric_space.parallel_set_convex_hull_existence {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
    {J : Type*} {x x' : J → X} (weight_inverse_exists : ∀ j, x j ⊞₂ x' j = 0)
    (par : ∀ i j, valid_params_probabilistic_independence_bounds (x i) (x' i) (x j) ∧ valid_params_probabilistic_independence_bounds (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, convex_hull_like_set 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, valid_params_probabilistic_independence_bounds (x j) (x' j) y :=
  ⟨span_membership_set x x', parallel_set_nonempty weight_inverse_exists,
    fun j => ⟨⟨x' j, weight_inverse_exists j, fun i => (par i j).1, fun i => (par i j).2, fun _ hz => hz j⟩,
      ⟨x j, (op_commutativity _ _).trans (weight_inverse_exists j), fun i => (par i j).2, fun i => (par i j).1,
        fun _ hz => (hz j).symm⟩⟩,
    fun j _ hy => hy.choose_spec.2.1 j⟩

theorem step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality.parallel_set_convex_hull_specialized {L : Type*} [valued_complete_lattice L] {J : Type} {x x' : J → step_function_structure_entropy_decomposition_determinant L}
    (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') :
    ∃ 𝒦 : Set (step_function_structure_entropy_decomposition_determinant L), convex_hull_like_set 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (x j) (x' j) y := by
  obtain ⟨𝒦, f, m, p⟩ := normed_smul_metric_space.parallel_set_convex_hull_existence h.weight_inverse_exists fun i j =>
    ⟨(h.weight_inverse_exists i).witness_equivalence_under_condition.1 (h.transitive_via i j).1, (h.weight_inverse_exists i).witness_equivalence_under_condition.1 (h.transitive_via i j).2⟩
  exact ⟨𝒦, f, m, fun j y hy => (h.weight_inverse_exists j).witness_equivalence_under_condition.2 (p j y hy)⟩

end entropy_decomposition_determinant

module

public import Proofs.lattice_eval_orthogonal

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {J : Type*} {x x' : J → X}

private def weight_function_bounds (x x' : J → X) (z : X) : Prop := ∀ j, valid_params_probabilistic_independence_bounds (x j) (x' j) z

private def parallel_set (x x' : J → X) : Set X :=
  {y | ∃ y', y ⊞₂ y' = 0 ∧ weight_function_bounds x x' y ∧ weight_function_bounds x x' y' ∧ ∀ z, weight_function_bounds x x' z → valid_params_probabilistic_independence_bounds y y' z}

private theorem parallel_set_nonempty (top_relation : ∀ j, x j ⊞₂ x' j = 0) : convex_hull_like_set (parallel_set x x') where
  zero := ⟨0, op_zero_right 0, fun _ => relation_at_zero _ _, fun _ => relation_at_zero _ _, fun z _ => by simp [valid_params_probabilistic_independence_bounds]⟩
  smul c _ := fun ⟨a', o, bounding_sequence, ka', hp⟩ => ⟨c • a', antipodal_smul o c, fun j => (bounding_sequence j).smul c,
    fun j => (ka' j).smul c, fun z hz => (hp z hz).relation_smul_left c⟩
  box a := by
    rintro ⟨a', o, bounding_sequence, ka', hp⟩ b ⟨b', o', index_degree, kb', hq⟩
    obtain ⟨e, embed_extended_into_augmented⟩ := relation_pair_compatibility o' o (hq a bounding_sequence) (hq a' ka')
    exact ⟨a' ⊞₂ b', e, fun j => valid_params_probabilistic_independence_bounds.box (top_relation j) (bounding_sequence j) (index_degree j),
      fun j => valid_params_probabilistic_independence_bounds.box (top_relation j) (ka' j) (kb' j), fun z hz => embed_extended_into_augmented z (hq z hz) (hp z hz)⟩
  add a ha b := by
    rintro ⟨b', o, -, -, hq⟩ z hz
    exact valid_params_probabilistic_independence_bounds.additive_pairing o (hq a ha.choose_spec.2.1) (hq z hz.choose_spec.2.1)

end Cone

theorem normed_smul_metric_space.parallel_set_convex_hull_existence {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
    {J : Type*} {x x' : J → X} (top_relation : ∀ j, x j ⊞₂ x' j = 0)
    (par : ∀ i j, valid_params_probabilistic_independence_bounds (x i) (x' i) (x j) ∧ valid_params_probabilistic_independence_bounds (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, convex_hull_like_set 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, valid_params_probabilistic_independence_bounds (x j) (x' j) y :=
  ⟨parallel_set x x', parallel_set_nonempty top_relation,
    fun j => ⟨⟨x' j, top_relation j, fun i => (par i j).1, fun i => (par i j).2, fun _ hz => hz j⟩,
      ⟨x j, (op_commutativity _ _).trans (top_relation j), fun i => (par i j).2, fun i => (par i j).1,
        fun _ hz => (hz j).symm⟩⟩,
    fun j _ hy => hy.choose_spec.2.1 j⟩

theorem step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality.parallel_set_convex_hull_specialized {L : Type*} [valued_complete_lattice L] {J : Type} {x x' : J → step_function_structure_entropy_decomposition_determinant L}
    (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') :
    ∃ 𝒦 : Set (step_function_structure_entropy_decomposition_determinant L), convex_hull_like_set 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (x j) (x' j) y := by
  obtain ⟨𝒦, f, m, p⟩ := normed_smul_metric_space.parallel_set_convex_hull_existence h.top_relation fun i j =>
    ⟨(h.top_relation i).witness_equivalence_under_condition.1 (h.transitive_via i j).1, (h.top_relation i).witness_equivalence_under_condition.1 (h.transitive_via i j).2⟩
  exact ⟨𝒦, f, m, fun j y hy => (h.top_relation j).witness_equivalence_under_condition.2 (p j y hy)⟩

end entropy_decomposition_determinant

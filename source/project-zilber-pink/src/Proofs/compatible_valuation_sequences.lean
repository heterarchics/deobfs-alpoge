module

public import Proofs.covering_ball_diffeq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.compatible_valuation_sequences
open normed_smul_metric_space katet_metric_space full_equivalence_data

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
theorem relation_preserved_under_isomorphism {d : equivariant_matroid_morphism a b} {X Y Z : full_equivalence_data a} {X' Y' Z' : full_equivalence_data b} (h : structured_height_bound X Y Z)
    (hX : d.perm_preserves_agreement_sets X X') (hY : d.perm_preserves_agreement_sets Y Y') (one_point_weighted_sum_probabilistic_independence_bounds : d.perm_preserves_agreement_sets Z Z') : structured_height_bound X' Y' Z' := by
  have hc := (hX.sub_right_in hY h.1).1
  have hs := hX.height_sum_le_bounded_arithmetic_instances_3 hY h (box_is_box_of hc)
  exact ⟨hc, one_point_weighted_sum_probabilistic_independence_bounds.1.trans hs.1.symm, one_point_weighted_sum_probabilistic_independence_bounds.2.trans hs.2.symm⟩
theorem orthogonal_pair_inner_product_zero (d : equivariant_matroid_morphism a b) (X : full_equivalence_data a)
    (h : fin_sum_inclusion (d.to_module_map (X.f 0)) (d.to_module_map (X.h 0)) = -p_adic_norm_formula (X.f 0) ^ 2) : d.good_matrix_predicate X :=
  antipodal_converse (by rw [equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, inverse_isometry_preserves_norm, inverse_isometry_preserves_norm, (antipodal_properties X.weight_inverse_exists).1])
    (by rw [h, equivariant_matroid_morphism.to_module_map, inverse_isometry_preserves_norm])
end Images

inductive tree_data_tree_pullback_submodule : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty tree_data_tree_pullback_submodule := ⟨.adj 0⟩
theorem exists_recurring_sequence : ∃ τ : ℕ → tree_data_tree_pullback_submodule, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat tree_data_tree_pullback_submodule
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

structure good_tuple_structure_polynomial_representation_and_determinant_solvers (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : equivariant_module K (eventually_basis_fixing_subgroup p)
  G : ℕ → full_equivalence_data O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, all_four_evals_vanish (G i) (G j)
section Snoc
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {G : ℕ → full_equivalence_data a} {n : ℕ} {W : full_equivalence_data a}
def extend_sequence_with_default (G : ℕ → full_equivalence_data a) (n : ℕ) (W : full_equivalence_data a) (i : ℕ) : full_equivalence_data a := if i ≤ n then G i else W
theorem extend_sequence_agrees_within_range {i : ℕ} (h : i ≤ n) : extend_sequence_with_default G n W i = G i := ite_eq_left h
theorem extend_sequence_at_target : extend_sequence_with_default G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
theorem extend_sequence_preserves_relation (h : ∀ i ≤ n, ∀ j ≤ n, all_four_evals_vanish (G i) (G j)) (hW : ∀ i ≤ n, all_four_evals_vanish (G i) W)
    (i j : ℕ) : all_four_evals_vanish (extend_sequence_with_default G n W i) (extend_sequence_with_default G n W j) := by
  unfold extend_sequence_with_default; split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.reflexive_bounded_linear_combination_extremality]
private theorem scalar_mul_preserves_relation_compatible_valuation_sequences {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (s : ℝ≥0) : all_four_evals_vanish (s • X) Y :=
  ⟨Y.weight_inverse_exists.mirror_smul_x h.1 s, Y.weight_inverse_exists.mirror_smul_x h.2.1 s, Y.weight_inverse_exists.mirror_smul_x h.2.2.1 s,
    Y.weight_inverse_exists.mirror_smul_x h.2.2.2 s⟩
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def constraint_prop_for_sequence {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (G : ℕ → full_equivalence_data a) (n : ℕ) : tree_data_tree_pullback_submodule → Prop
  | .comb i j s t => i ≤ n → j ≤ n → structured_height_bound ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → good_pair_structure_bounded_linear_combination_extremality (G i) (G (n + 1))
private theorem extend_sequence_with_target {n : ℕ} (S : good_tuple_structure_polynomial_representation_and_determinant_solvers K p n) (W : full_equivalence_data S.O.a) (hW : ∀ i ≤ n, all_four_evals_vanish (S.G i) W)
    (t : tree_data_tree_pullback_submodule) (h : constraint_prop_for_sequence (extend_sequence_with_default S.G n W) n t) : ∃ (T : good_tuple_structure_polynomial_representation_and_determinant_solvers K p (n + 1)) (d : equivariant_matroid_morphism S.O.a T.O.a),
      (∀ i ≤ n, d.perm_preserves_agreement_sets (S.G i) (T.G i)) ∧ constraint_prop_for_sequence T.G n t :=
  ⟨⟨S.O, extend_sequence_with_default S.G n W, fun i _ j _ => extend_sequence_preserves_relation S.compat hW i j⟩, (equivariant_morphism_structure.identity_2 _).map_gen_x,
    fun i hi => by dsimp only; rw [extend_sequence_agrees_within_range hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.approximate_function {n : ℕ} (S : good_tuple_structure_polynomial_representation_and_determinant_solvers K p n) (t : tree_data_tree_pullback_submodule) : ∃ (T : good_tuple_structure_polynomial_representation_and_determinant_solvers K p (n + 1)) (d : equivariant_matroid_morphism S.O.a T.O.a),
    (∀ i ≤ n, d.perm_preserves_agreement_sets (S.G i) (T.G i)) ∧ constraint_prop_for_sequence T.G n t := by
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine extend_sequence_with_target S (full_equivalence_data.box _ _ hc) (fun k hk => ?_) _ fun _ _ => ?_
      · exact ((box_is_box_of hc).sub_right_in (scalar_mul_preserves_relation_compatible_valuation_sequences (S.compat i hij.1 k hk) _)
          (scalar_mul_preserves_relation_compatible_valuation_sequences (S.compat j hij.2 k hk) _)).symm
      · rw [extend_sequence_at_target, extend_sequence_agrees_within_range hij.1, extend_sequence_agrees_within_range hij.2]; exact box_is_box_of hc
    · exact extend_sequence_with_target S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _
        fun hi hj => (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, perm_avoiding_bound⟩ := sum_coprincipal_collapse S.O (fun k : Fin (n + 1) => S.G k) (fun k l =>
        S.compat k (Nat.le_of_lt_succ k.2) l (Nat.le_of_lt_succ l.2)) ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k => if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ => ?_⟩, d,
        fun k hk => ?_, fun _ => ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).sub_right_in (hd ⟨l, hl⟩)
          (S.compat k (Nat.le_of_lt_succ hk) l (Nat.le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.reflexive_bounded_linear_combination_extremality]
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hk)]
        exact hd ⟨k, Nat.lt_succ_of_le hk⟩
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact perm_avoiding_bound
    · exact extend_sequence_with_target S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _ fun h => (hi h).elim

end entropy_decomposition_determinant.probabilistic_independence_bounds.compatible_valuation_sequences

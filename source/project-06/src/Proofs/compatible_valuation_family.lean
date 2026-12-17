module

public import Proofs.norm_bound_section

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.compatible_valuation_sequences
open normed_smul_metric_space katet_metric_space full_equivalence_data

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
theorem relation_preserved_under_distance {d : equivariant_matroid_morphism a b} {X Y Z : full_equivalence_data a} {X' Y' Z' : full_equivalence_data b} (h : good_tuple_structure_growth_sequence_moments X Y Z)
    (hX : d.perm_preserves_agreement_sets X X') (hY : d.perm_preserves_agreement_sets Y Y') (morphism_evaluation_at_points : d.perm_preserves_agreement_sets Z Z') : good_tuple_structure_growth_sequence_moments X' Y' Z' := by
  have hc := (hX.Le_implies_mem hY h.1).1
  have hb := hX.eval_finset_sum_valuation_height_bounds_5 hY h (box_is_box_of hc)
  exact ⟨hc, morphism_evaluation_at_points.1.trans hb.1.symm, morphism_evaluation_at_points.2.trans hb.2.symm⟩
theorem distance_implies_orthogonality_condition (d : equivariant_matroid_morphism a b) (X : full_equivalence_data a) (h : inner_product_form (d.to_module_map (X.f 0)) (d.to_module_map (X.h 0)) = -poly_resultant (X.f 0) ^ 2) :
    d.good_matrix_predicate X := by
  refine dist_zero_sufficient ?_ ?_
  · rw [equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3, (dist_zero_characterization X.H_dominates_image).1]
  · rw [h, equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3]
end Images

inductive tree_data_tree_pullback_submodule : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty tree_data_tree_pullback_submodule := ⟨.adj 0⟩
theorem constraint_type_frequently_hit : ∃ τ : ℕ → tree_data_tree_pullback_submodule, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat tree_data_tree_pullback_submodule
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

structure compatible_valuation_family_structure (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : equivariant_module K (eventually_basis_fixing_subgroup p)
  G : ℕ → full_equivalence_data O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, all_four_evals_vanish (G i) (G j)
section Snoc
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {G : ℕ → full_equivalence_data a} {n : ℕ} {W : full_equivalence_data a}
def extend_sequence_with_default (G : ℕ → full_equivalence_data a) (n : ℕ) (W : full_equivalence_data a) (i : ℕ) : full_equivalence_data a := if i ≤ n then G i else W
theorem extend_sequence_agrees_within_range {i : ℕ} (h : i ≤ n) : extend_sequence_with_default G n W i = G i := ite_eq_left h
theorem extend_sequence_default_at_boundary : extend_sequence_with_default G n W (n + 1) = W := ite_eq_right n.not_succ_le_self
theorem extended_sequence_pairwise_compatible (h : ∀ i ≤ n, ∀ j ≤ n, all_four_evals_vanish (G i) (G j)) (hW : ∀ i ≤ n, all_four_evals_vanish (G i) W) (i j : ℕ) :
    all_four_evals_vanish (extend_sequence_with_default G n W i) (extend_sequence_with_default G n W j) := by
  unfold extend_sequence_with_default
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.equiv_relation_reflexive]
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def constraint_prop_for_sequence {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (G : ℕ → full_equivalence_data a) (n : ℕ) : tree_data_tree_pullback_submodule → Prop
  | .comb i j s t => i ≤ n → j ≤ n → good_tuple_structure_growth_sequence_moments ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → good_pair_structure_bounded_linear_combination_extremality (G i) (G (n + 1))
private theorem extend_compatible_sequence_satisfying_constraint {n : ℕ} (S : compatible_valuation_family_structure K p n) (W : full_equivalence_data S.O.a) (hW : ∀ i ≤ n, all_four_evals_vanish (S.G i) W) (t : tree_data_tree_pullback_submodule)
    (h : constraint_prop_for_sequence (extend_sequence_with_default S.G n W) n t) :
    ∃ (T : compatible_valuation_family_structure K p (n + 1)) (d : equivariant_matroid_morphism S.O.a T.O.a), (∀ i ≤ n, d.perm_preserves_agreement_sets (S.G i) (T.G i)) ∧ constraint_prop_for_sequence T.G n t :=
  ⟨⟨S.O, extend_sequence_with_default S.G n W, fun i _ j _ => extended_sequence_pairwise_compatible S.compat hW i j⟩, (group_compatible_matroid_morphism.Le_refl _).map_gen_x,
    fun i hi => by simp only [extend_sequence_agrees_within_range hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem compatible_valuation_family_structure.succ_construction {n : ℕ} (S : compatible_valuation_family_structure K p n) (t : tree_data_tree_pullback_submodule) :
    ∃ (T : compatible_valuation_family_structure K p (n + 1)) (d : equivariant_matroid_morphism S.O.a T.O.a), (∀ i ≤ n, d.perm_preserves_agreement_sets (S.G i) (T.G i)) ∧ constraint_prop_for_sequence T.G n t := by
  have idle : ∀ i ≤ n, all_four_evals_vanish (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h : i ≤ n ∧ j ≤ n
    · have hs := box_is_box_of ((S.compat i h.1 j h.2).smul s t)
      have left : ∀ (c : ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, all_four_evals_vanish (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using (S.compat k hk l hl).smul c 1
      refine extend_compatible_sequence_satisfying_constraint S _ (fun k hk => (hs.Le_implies_mem (left _ i h.1 k hk) (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [extend_sequence_agrees_within_range hi, extend_sequence_agrees_within_range hj, extend_sequence_default_at_boundary]
    · exact extend_compatible_sequence_satisfying_constraint S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h : i ≤ n
    · obtain ⟨O', d, G', P, eval_shift_hom, hP, good_pair_extremality⟩ := sum_coprincipal_collapse S.O (fun k : Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → full_equivalence_data O'.a, ∀ k : Set.Iic n, G' k = G k :=
        ⟨fun k => if hk : k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at eval_shift_hom hP good_pair_extremality
      have hc : ∀ k ≤ n, ∀ l ≤ n, all_four_evals_vanish (G k) (G l) := fun k hk l hl =>
        ((eval_shift_hom ⟨k, hk⟩).Le_implies_mem (eval_shift_hom ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', extend_sequence_with_default G n P, fun k _ l _ => extended_sequence_pairwise_compatible hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [extend_sequence_agrees_within_range hk]
        exact eval_shift_hom ⟨k, hk⟩
      · change good_pair_structure_bounded_linear_combination_extremality (extend_sequence_with_default G n P i) (extend_sequence_with_default G n P (n + 1))
        rwa [extend_sequence_agrees_within_range h, extend_sequence_default_at_boundary]
    · exact extend_compatible_sequence_satisfying_constraint S _ idle _ fun hi => absurd hi h

end entropy_decomposition_determinant.probabilistic_independence_bounds.compatible_valuation_sequences

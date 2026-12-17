module

public import Proofs.compatible_valuation_family

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.compatible_valuation_sequences
open normed_smul_metric_space katet_metric_space full_equivalence_data

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem pi_adic_approximation (S : ∀ n, compatible_valuation_family_structure K p n) (d : ∀ n, equivariant_matroid_morphism (S n).O.a (S (n + 1)).O.a)
    (eval_shift_hom : ∀ n, ∀ i ≤ n, (d n).perm_preserves_agreement_sets ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : equivariant_module K (eventually_basis_fixing_subgroup p)) (l : ∀ n, equivariant_matroid_morphism (S n).O.a Ω.a) (Y : ℕ → full_equivalence_data Ω.a),
      ∀ n, ∀ i ≤ n, (l n).perm_preserves_agreement_sets ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, comm, hip⟩ := inverse_limit_existence (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, norm_from_origin (((S n).G i).f 0) = norm_from_origin (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(eval_shift_hom n i hn).1, equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3, ih]
  have step_bound_transfer : ∀ i, (l i).is_orthogonal_all_levels ((S i).G i) := fun i =>
    distance_implies_orthogonality_condition _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(eval_shift_hom n i hn).1, (eval_shift_hom n i hn).2, by rw [← norm i n hn]; exact (dist_zero_characterization ((S n).G i).H_dominates_image).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (step_bound_transfer i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact map_is_related_to_image_under_distance_map _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (eval_shift_hom n i hn).1, comm], by rw [ih.2, (eval_shift_hom n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem constraint_prop_for_sequence.distance_map_preserves {n : ℕ} {S : compatible_valuation_family_structure K p (n + 1)} {t : tree_data_tree_pullback_submodule} (h : constraint_prop_for_sequence S.G n t) {Ω : equivariant_module K (eventually_basis_fixing_subgroup p)}
    {l : equivariant_matroid_morphism S.O.a Ω.a} {Y : ℕ → full_equivalence_data Ω.a} (hl : ∀ i ≤ n + 1, l.perm_preserves_agreement_sets (S.G i) (Y i)) : constraint_prop_for_sequence Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => relation_preserved_under_distance (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).distance_map_preserves S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem diagonalization_with_separated_values (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (X : full_equivalence_data O.a) (τ : ℕ → tree_data_tree_pullback_submodule) :
    ∃ (Ω : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a Ω.a) (Y : ℕ → full_equivalence_data Ω.a), d.perm_preserves_agreement_sets X (Y 0) ∧
      (∀ i j, all_four_evals_vanish (Y i) (Y j)) ∧ ∀ n, constraint_prop_for_sequence Y n (τ n) := by
  choose next d eval_shift_hom done using fun n (S : compatible_valuation_family_structure K p n) => S.hensel_derivative_val_one_factorization (τ n)
  let S : ∀ n, compatible_valuation_family_structure K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.equiv_relation_reflexive⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := pi_adic_approximation S (fun n => d n (S n)) fun n => eval_shift_hom n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).distance_map_preserves (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).Le_implies_mem (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end entropy_decomposition_determinant.probabilistic_independence_bounds.compatible_valuation_sequences

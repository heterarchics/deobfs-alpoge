module

public import Proofs.compatible_valuation_sequences

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.compatible_valuation_sequences
open normed_smul_metric_space katet_metric_space full_equivalence_data

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem limit_exists_in_imC (S : ∀ n, good_tuple_structure_polynomial_representation_and_determinant_solvers K p n) (d : ∀ n, equivariant_matroid_morphism (S n).O.a (S (n + 1)).O.a)
    (eval_shift_hom : ∀ n, ∀ i ≤ n, (d n).perm_preserves_agreement_sets ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : equivariant_module K (eventually_basis_fixing_subgroup p)) (l : ∀ n, equivariant_matroid_morphism (S n).O.a Ω.a) (Y : ℕ → full_equivalence_data Ω.a),
      ∀ n, ∀ i ≤ n, (l n).perm_preserves_agreement_sets ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, hl, hip⟩ := direct_limit_exists (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → p_adic_norm_formula (((S n).G i).f 0) = p_adic_norm_formula (((S i).G i).f 0) ∧
      (l n).to_module_map (((S n).G i).f 0) = (l i).to_module_map (((S i).G i).f 0) ∧
      (l n).to_module_map (((S n).G i).h 0) = (l i).to_module_map (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rw [(eval_shift_hom n i h).1, (eval_shift_hom n i h).2, hl, hl, equivariant_matroid_morphism.to_module_map, inverse_isometry_preserves_norm]; exact ih
  have keep : ∀ i, (l i).good_matrix_predicate ((S i).G i) := fun i ↦ orthogonal_pair_inner_product_zero _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(eval_shift_hom m i hm).1,
      (eval_shift_hom m i hm).2, (antipodal_properties ((S m).G i).weight_inverse_exists).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem constraint_prop_for_sequence.distance_pair_transfer {n : ℕ} {S : good_tuple_structure_polynomial_representation_and_determinant_solvers K p (n + 1)} {t : tree_data_tree_pullback_submodule} (h : constraint_prop_for_sequence S.G n t)
    {Ω : equivariant_module K (eventually_basis_fixing_subgroup p)} {l : equivariant_matroid_morphism S.O.a Ω.a} {Y : ℕ → full_equivalence_data Ω.a}
    (hl : ∀ i ≤ n + 1, l.perm_preserves_agreement_sets (S.G i) (Y i)) : constraint_prop_for_sequence Y n t := by
  cases t
  exacts [fun a b ↦ relation_preserved_under_isomorphism (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).distance_pair_transfer S.O.one (hl _ a.step) (hl _ le_rfl)]

theorem existence_of_approximating_sequence_compatible_valuation_sequences (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (X : full_equivalence_data O.a) (τ : ℕ → tree_data_tree_pullback_submodule) :
    ∃ (Ω : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a Ω.a) (Y : ℕ → full_equivalence_data Ω.a), d.perm_preserves_agreement_sets X (Y 0) ∧
      (∀ i j, all_four_evals_vanish (Y i) (Y j)) ∧ ∀ n, constraint_prop_for_sequence Y n (τ n) := by
  choose T e eval_shift_hom done using fun n (S : good_tuple_structure_polynomial_representation_and_determinant_solvers K p n) ↦ S.approximate_function
  let S : ∀ n, good_tuple_structure_polynomial_representation_and_determinant_solvers K p n := fun n ↦
    Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.reflexive_bounded_linear_combination_extremality⟩ (fun n S ↦ T n S (τ n)) n
  obtain ⟨Ω, l, Y, h⟩ := limit_exists_in_imC S (fun n ↦ e n (S n) (τ n)) fun n ↦ eval_shift_hom n (S n) (τ n)
  refine ⟨Ω, l 0, Y, h 0 0 le_rfl, fun i j ↦ ?_, fun n ↦ (done n _ _).distance_pair_transfer (h (n + 1))⟩
  have a : i ≤ i + j := le_self_add
  exact ((h _ i a).sub_right_in (h _ j le_add_self) ((S _).compat i a j le_add_self)).1

end entropy_decomposition_determinant.probabilistic_independence_bounds.compatible_valuation_sequences

module

public import Proofs.lift_factorization
public import Proofs.lift_approximation_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l : ℝ}

def lift_extension_condition (D : dense_data_structure W) (η l : ℝ) {j : ℕ} (G : divisibility_structure W j) (G' q : divisibility_structure W (j + 1)) : Prop :=
  ∃ O : valuation_lift_structure D η l G, O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G' ∧ O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) q ∧
    ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, proper_analytic_action_data L →
    dist (meet_ladder W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem exists_lift_extension (h : valid_params_probabilistic_independence_bounds p η l) {j : ℕ} {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G) :
    ∃ G' q, good_function_structure_probabilistic_independence_bounds D η l (j + 1) G' ∧ lift_extension_condition D η l G G' q := by
  obtain ⟨O⟩ := nonempty_extension_probabilistic_independence_bounds h hG
  have hx : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal)
      (fun E => l.toNNReal • lift_one_plus G E) := by
    simpa [Set.indicator_univ, Pi.smul_def] using (O.lift_one_one h hG).smul h hG l.toNNReal
  obtain ⟨q, hq, -⟩ := O.lift_factorization_through_quotient h hG MeasurableSet.univ (Set.subset_univ _) hx
  have ⟨G', hG', hd⟩ := O.lift_approximation_existence h hG hq
  exact ⟨_, q, hG'.lift_preserves_property_probabilistic_independence_bounds h hG, O, hG', hq, hd⟩
structure iterative_sequence_structure (D : dense_data_structure W) (η l : ℝ) where
  G : ∀ j, divisibility_structure W j
  q : ∀ j, divisibility_structure W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, good_function_structure_probabilistic_independence_bounds D η l j (G j)
  step : ∀ j, lift_extension_condition D η l (G j) (G (j + 1)) (q j)

theorem nonempty_lift_structure (h : valid_params_probabilistic_independence_bounds p η l) : Nonempty (iterative_sequence_structure D η l) := by
  choose iterate_99 q hg hs using fun j G (hG : good_function_structure_probabilistic_independence_bounds D η l j G) => exists_lift_extension h hG
  let T : ∀ j, {G : divisibility_structure W j // good_function_structure_probabilistic_independence_bounds D η l j G} := fun j =>
    Nat.rec ⟨_, G_well_defined_at_zero h⟩ (fun j G => ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j => (T j).1, fun j => q j _ (T j).2, rfl, fun j => (T j).2, fun j => hs j _ (T j).2⟩⟩
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds

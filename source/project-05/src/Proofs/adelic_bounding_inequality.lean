module

public import Proofs.gaussian_step_distance_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice

def lower_bound_set : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : boolean_formula α),
  x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ tree_leaf_count_rational_projection_lattice_bounds x * (4 + tree_leaf_count_rational_projection_lattice_bounds x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      join_meet_val_diff (A.red P (x.eval f)) (x.eval V) ≤ tree_sum_eval (fun a => join_meet_val_diff (A.red P (f a)) (V a)) x + tree_leaf_count_rational_projection_lattice_bounds x * η

theorem adelic_bounding_from_period_and_valuation_conditions (r2 : galois_root_adjoin) (double_poly_map : small_exceptional_set_existence) : lower_bound_set := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := double_poly_map A d α f D η x hx hη
  exact ⟨B, hB, fun P theta_in_nonunits V => (r2 A d P α f V x (boolean_formula.holds_free_lattice_evaluation.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P theta_in_nonunits))⟩

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle

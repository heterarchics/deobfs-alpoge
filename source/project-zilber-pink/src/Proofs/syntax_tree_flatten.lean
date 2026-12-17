import Proofs.matrix_eval_uniqueness

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski

namespace syntax_tree_flattening

def flatten_syntax_tree {α : Type} : boolean_formula α → List α
  | .atom a => [a]
  | .sup x y => flatten_syntax_tree x ++ flatten_syntax_tree y
  | .inf x y => flatten_syntax_tree x ++ flatten_syntax_tree y

theorem membership_check_on_flattened {α : Type} (x : boolean_formula α) : x.holds_free_lattice_evaluation (· ∈ flatten_syntax_tree x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end syntax_tree_flattening

open syntax_tree_flattening in
theorem matrix_evaluation_substitution_under_hypotheses (h₁ : matrix_construction_identities) (h₂ : lattice_eval_monotonicity) : syntax_tree_flattening := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc one_point_weighted_sum_probabilistic_independence_bounds hw
  obtain ⟨E, hE, Z_satisfies_relation⟩ := hc.transport (τ := fun _ : Fin (flatten_syntax_tree x).length => G.seminorm_structure dep) Z (Matrix.of w)
    (fun i => identity_matrix_from_single dep ((flatten_syntax_tree x).get i).y)
    (fun i => G.wt dep ((flatten_syntax_tree x).get i).s ((flatten_syntax_tree x).get i).t) one_point_weighted_sum_probabilistic_independence_bounds hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (identity_matrix_from_single dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.apply_group_element_at_index dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := Z_satisfies_relation ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (membership_check_on_flattened x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((flatten_syntax_tree x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization

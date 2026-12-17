import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation.approximation_transfer_3
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)

theorem up_eval_max_node_bound (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) {𝔏 : Type} [Lattice 𝔏] (val : cone_small_valuation T → 𝔏)
    (b : Bool) (x₀ : boolean_formula (bounded_height_framework.move_type T.ι T.V)) (l : List (boolean_formula (bounded_height_framework.move_type T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (boolean_formula.supList x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (boolean_formula.supList x₀ l)).eval val := by
  simp only [up, boolean_formula.eval_bind_free_lattice_evaluation]
  exact (boolean_formula.cons_eval_le_iff_free_lattice_evaluation_2 _).1 (le_refl _)

theorem rule_conclusion_evaluation_bound : rule_conclusion_eval_bound := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := up_eval_max_node_bound T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end bounded_height_framework.E.local_field_graph_evaluation.approximation_transfer_3

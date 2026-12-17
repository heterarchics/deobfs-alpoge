import Proofs.valuation_submodule_constructions
import Proofs.submodule_valuation_bound
import Proofs.valuation_bound_generation
set_option autoImplicit false

namespace transcendence_main_conjectures.intermediate_field_valuation.C
open Set transcendence_main_conjectures.C
theorem valuation_to_finite_sequence_result : transcendence_main_conjectures.C.valuation_to_finite_sequence := by
  intro F K _ _ _ _ fg σ _ _ y D teichmuller_rep_eval ι κ _ Θ b f m h
  obtain ⟨Z₀, morphism_evaluation_at_points⟩ := id fg
  obtain ⟨M, x, q, X, u, h1, h2, h3⟩ := derivation_approximation_framework.valuation_bound_construction.finite_generation_with_valuation_bound (F := F) (α := {S : Set K // S.Finite}) (fun O _ _ _ s => derivation_approximation_framework.valuation_submodule_bounds.valuation_prod_subset_bound O s) (fun u => ∀ A, u.1 ⊆ A → integral_valuation_lift D Θ b m f A)
    (fun u => u.1) (fun u => u.2) (fun O o => by
      rcases h O o with a | ⟨ε, l, g, B, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩
      · exact ⟨⟨_, finite_range f⟩, fun _ => .inl, a⟩
      refine ⟨⟨_, (((finite_range fun i => l ^ B * g i).union (finite_range fun i => l ^ B / g i)).union
        (((finite_range f).insert 1).image (· / (ε * det_valuation D g / Θ) ^ m))).insert l⟩, fun A s => .inr ⟨ε, l, g, B, a1, a2, s (.inl rfl), a_le_t_minus_invR_times_J_with_Q,
          fun i => ⟨s (.inr (.inl (.inl ⟨i, rfl⟩))), s (.inr (.inl (.inr ⟨i, rfl⟩)))⟩, fun a v => s (.inr (.inr ⟨a, v, rfl⟩))⟩, ?_⟩
      exact insert_subset a3 (union_subset (union_subset (range_subset_iff.2 fun i => (ackermann_bound_by_A i).1) (range_subset_iff.2 fun i => (ackermann_bound_by_A i).2)) (image_subset_iff.2 iterate_ack_four_le_ack_six))) Z₀.finite_toSet
  refine ⟨M, x, h1 (.inl rfl), top_le_iff.1 (morphism_evaluation_at_points.ge.trans (IntermediateField.adjoin.mono _ _ _ ((subset_insert _ _).trans h1))), q, X, fun i => ?_, h3⟩
  obtain ⟨c, x0, t⟩ := h2 i
  exact ⟨x0, mul_one (X i) ▸ t 1 (.inl rfl), c _ fun a v => ⟨_, t a (.inr v), mul_div_cancel_left₀ a x0⟩⟩
end transcendence_main_conjectures.intermediate_field_valuation.C

module
public import Proofs.iterate_admissibility_conjectures

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds

namespace monotone_degree_bound_for_iterates

theorem bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : elimination_height_bounds.choice_admissibility β m G) : elimination_height_bounds.choice_admissibility β n G :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

end monotone_degree_bound_for_iterates

theorem monotonicity_of_height_bound : monotone_degree_bound_for_iterates := by
  intro d e C e' C' he hC h n σ ν B _ _ _ _ _ _ β ρ hcard hρ F _ _ hd x v hx det_bound_divisibility boolean_component_weight h_weight_cond
  rcases h n σ ν B β ρ hcard hρ F hd x v hx det_bound_divisibility boolean_component_weight h_weight_cond with ⟨H, kernel_nonzero, hs, hz⟩ | hle
  · exact Or.inl ⟨H, kernel_nonzero, monotone_degree_bound_for_iterates.bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 (he n) hs, hz⟩
  · refine Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl ?_)))
    exact_mod_cast hC n

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds

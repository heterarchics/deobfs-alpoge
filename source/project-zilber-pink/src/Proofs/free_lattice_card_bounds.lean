import Proofs.bounded_field_degree_2

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.Y
variable [sc_extended_class] {S : bound_predicate} {i n l b : ℕ} {α β : Type} [Fintype α] [Fintype β]
instance [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card α + Fintype.card β)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card (α ⊕ β))) i :=
  .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card α + Fintype.card β)) fun _ h => Fintype.card_sum.trans_le h
instance [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card α * Fintype.card β)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card (α × β))) i :=
  .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card α * Fintype.card β)) fun _ h => (Fintype.card_prod _ _).trans_le h
instance [DecidableEq α] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card β ^ Fintype.card α)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card (α → β))) i :=
  .tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card β ^ Fintype.card α)) fun _ h => Fintype.card_fun.trans_le h
omit [Fintype α] [Fintype β] in
theorem bounded_integer_matrix_predicate_at_zero {M : Matrix α β ℤ} (h : ∀ i j, (M i j).natAbs ≤ b) : shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds b) (theta_function_properties_trace_identities_and_valuation_bounds M) 0 := ⟨fun _ e i j => (h i j).trans e⟩
theorem standard_hilbert_inequality_weight_bound_instance {H : frobenius_lift_framework.graded_structure n l} (σ : algebraic_group_decomposition.Std H) : shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds n) (theta_function_properties_trace_identities_and_valuation_bounds H.wt) 0 := ⟨fun _ e i j => ((algebraic_group_decomposition.weight_entry_bound σ i).2 j).le.trans e⟩
theorem finite_set_upper_bound_degree_addition {j : ℕ} {α : Type 1} [has_bound_predicate α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) i)
    [h : ∀ a, shift_le_out (S.tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds a)) (theta_function_properties_trace_identities_and_valuation_bounds (c a)) j] : root_system_parameters S (Nat.add j i) theta_function_properties_trace_identities_and_valuation_bounds fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (bound_A_monotone i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (shift_add_growth_bound_predicates j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem conditional_index {k : ℕ} {β : Type 1} {F : β → bound_predicate} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, growth_param_conditions R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : root_system_parameters S k F P :=
  .of_exists_and_bound o fun R s => (h _ (at_2 R) (S.mono s (bound_A_monotone 2 R))).imp fun c h => ⟨(F c).mono h.1 ((infl_bound_via_A j R).trans (tower_index_monotone Le.le le_rfl)), h.2⟩
omit [sc_extended_class] in
theorem weight_matrix_product_bound {H : frobenius_lift_framework.graded_structure n l} (σ : algebraic_group_decomposition.Std H) (k k') : (∑ a, H.wt a k * H.wt a k').natAbs ≤ n * (n * n) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n * n) fun a _ => (Int.natAbs_mul _ _).trans_le
    (Nat.mul_le_mul ((algebraic_group_decomposition.weight_entry_bound σ a).2 k).le ((algebraic_group_decomposition.weight_entry_bound σ a).2 k').le)).trans_eq (by simp))
end fast_growing_bounds_algebraic.bounded_field_degree_framework

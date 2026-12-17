import Proofs.arithmetical_definability

set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.bounded_quantifier_satisfaction_transfer
open MvPolynomial
def six_element_vector_list (φ : tangent_space_structure) : tangent_space_structure := .multi_poly_index_map id (fun _ i => 2 * i + 1) .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .snd)).to₂ φ
theorem odd_index_doubling_satisfaction (K : Type) [Field K] (φ : tangent_space_structure) (n : ℕ) (e e' : ℕ → K) : (six_element_vector_list φ).truncation_cone_approximation K n (interleave_sequences_arithmetical_definability e e') ↔ φ.truncation_cone_approximation K n e' := by
  show φ.truncation_cone_approximation K n (fun i => interleave_sequences_arithmetical_definability e e' (2 * i + 1)) ↔ _
  rw [show (fun i => interleave_sequences_arithmetical_definability e e' (2 * i + 1)) = e' from _root_.funext fun i => by rw [interleave_sequences_arithmetical_definability, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]]
def mollified_bound (φ : tangent_space_structure) : tangent_space_structure := .not (.ex (six_element_vector_list (.all (.not φ))))
theorem bounded_universal_satisfaction (K : Type) [Field K] (φ : tangent_space_structure) (k W : ℕ) (e : ℕ → K) : (mollified_bound φ).truncation_cone_approximation K (Nat.pair k W) e ↔ ∀ e', ∃ w < W, φ.truncation_cone_approximation K (Nat.pair k w) e' := by
  show (¬ ∃ e', (six_element_vector_list (.all (.not φ))).truncation_cone_approximation K _ (interleave_sequences_arithmetical_definability e e')) ↔ _
  simp only [odd_index_doubling_satisfaction]
  simp [tangent_space_structure.truncation_cone_approximation]
theorem satisfaction_independent_of_alg_closed_field (root_of_unity_map : algebraic_witness_property) (φ : tangent_space_structure) (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] : φ.truncation_cone_approximation K n 0 ↔ φ.truncation_cone_approximation ℂ n 0 := by
  obtain ⟨T, h⟩ := root_of_unity_map φ n
  simp only [h K, h ℂ, aeval_zero, eq_intCast, ne_eq, Int.cast_eq_zero]
theorem valuation_composition_identity_bounded_quantifier_satisfaction_transfer (j : ℕ) : valuation_subring_not_mem_iff (formal_provable_type_class_framework.trivial_type_class analytic_chart_data_structure) j = j := (Nat.succ_iterate 0 j).trans (zero_add j)

theorem full_chain_implication_bounded_quantifier_satisfaction_transfer : full_chain_implication_arithmetical_definability := by
  rintro computable_bound_existence_established root_of_unity_map compact_set_of_matrices rep subfield_gen abs P ⟨φ, hφ⟩ tot
  have : ∀ s, Nonempty (analytic_chart_data_structure s) := fun s => by cases s <;> infer_instance
  let option_condition : ℕ → ℕ → Prop := fun k B => ∀ W < B, ¬ (mollified_bound φ).truncation_cone_approximation ℂ (Nat.pair k W) 0
  have scaled_product_as_nonneg_real := formal_provable_type_class_framework.bounded_degree_condition_witness_weighted_valuation.hd (analytic_chart_data_structure := analytic_chart_data_structure) [.n, .n] .n
  have auxiliary_expr_a23 := (formal_provable_type_class_framework.bounded_degree_condition_witness_weighted_valuation.hd (analytic_chart_data_structure := analytic_chart_data_structure) [.n] .n).drop_prefix_x .n
  have commutator_defect_with_ab := ((formal_provable_type_class_framework.bounded_degree_condition_witness_weighted_valuation.hd (analytic_chart_data_structure := analytic_chart_data_structure) [] .n).drop_prefix_x .n).drop_prefix_x .n
  have F := ((formal_provable_type_class_framework.formula_in_context.range_x_subset_elim_x_y option_condition commutator_defect_with_ab auxiliary_expr_a23).and ((formal_provable_type_class_framework.formula_in_context.range_x_subset_elim_x_y (· < ·) scaled_product_as_nonneg_real auxiliary_expr_a23).and (formal_provable_type_class_framework.formula_in_context.range_x_subset_elim_x_y ((mollified_bound φ).truncation_cone_approximation ℂ) (formal_provable_type_class_framework.bounded_degree_condition_witness_weighted_valuation.ap (c := .n) Nat.pair commutator_defect_with_ab scaled_product_as_nonneg_real) (formal_provable_type_class_framework.bounded_degree_condition_witness_weighted_valuation.bound_card_product_function_space _ .e 0)))).not.all.all.all
  have E : formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => ∀ x B W, ¬ (M.range_x_subset_elim_x_y (a := .n) (b := .n) option_condition x B ∧ M.range_x_subset_elim_x_y (a := .n) (b := .n) (· < ·) W B ∧
      M.range_x_subset_elim_x_y (a := .n) (b := .e) ((mollified_bound φ).truncation_cone_approximation ℂ) (M.ap (a := .n) (b := .n) (c := .n) Nat.pair x W) (M.bound_card_product_function_space (a := .e) 0)) := ⟨_, F, fun x B W h => h.1 W h.2.1 h.2.2, fun _ h => h⟩
  obtain ⟨G, g, hG⟩ := computable_bound_existence_established sort_tag analytic_chart_data_structure .n (0 : ℕ) (fun a _ : ℕ => a + 1) (· < ·) option_condition (((E.holds_for_and (rep.1 _ Primrec₂.natPair)).holds_for_and (subfield_gen.holds_for_and (abs (mollified_bound φ)))).mono (by
    rintro M ⟨⟨a, b⟩, ⟨⟨K, implies_sieve_eventually, c1, c2⟩, -⟩, d⟩ k B h u
    obtain ⟨W, hW⟩ := compact_set_of_matrices (six_element_vector_list φ) (Nat.pair k) 0 fun e => (tot k e).imp fun w v => (odd_index_doubling_satisfaction ℂ φ _ 0 e).2 ((hφ (k, w) e).1 v)
    refine a (valuation_subring_not_mem_iff M k) B (valuation_subring_not_mem_iff M (W + 1)) ⟨u, h _, ?_⟩
    rw [b, d K implies_sieve_eventually, bounded_universal_satisfaction, ← bounded_universal_satisfaction _ φ k _ 0, satisfaction_independent_of_alg_closed_field root_of_unity_map, bounded_universal_satisfaction]
    exact fun e => (hW e).imp fun w v => ⟨Nat.lt_succ_of_le v.1, (odd_index_doubling_satisfaction ℂ φ _ 0 e).1 v.2⟩))
  refine ⟨G, g, fun k e => by_contra fun n => hG k (G k + 1) (fun j h => (congrArg (fun x : ℕ => x < G k + 1) (valuation_composition_identity_bounded_quantifier_satisfaction_transfer j)).mpr (Nat.lt_succ_of_le h)) ((congrArg (option_condition · (G k + 1)) (valuation_composition_identity_bounded_quantifier_satisfaction_transfer k)).mpr fun W h v => n ?_)⟩
  obtain ⟨w, period_matrix_col0, period_matrix_col1⟩ := (bounded_universal_satisfaction ℂ φ k W 0).1 v e
  exact ⟨w, by omega, (hφ (k, w) e).2 period_matrix_col1⟩
end arithmetical_definability.bounded_quantifier_satisfaction_transfer

import Proofs.schmidt_frame_properties
import Proofs.good_element_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem number_field_finite_subset_range (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (Z : Finset dual_algebraic_closure_Q) : ∃ (E : Type) (_ : Field E) (_ : NumberField E)
    (_ : Algebra E dual_algebraic_closure_Q) (_ : Ext E), (0 : ℝ) < finrank ℚ E ∧ ∀ a ∈ Z, is_rational_over E a := by
  obtain ⟨E, _, _, _, -, h⟩ := (hp.plain ℚ).2.1 Z
  obtain ⟨T, -⟩ := hp.ext E
  exact ⟨E, _, inferInstance, _, T, by exact_mod_cast finrank_pos, h⟩

theorem log_max_sup_bound {κ : Type} [Fintype κ] (x : κ → ℝ) :
    Real.log (max 1 (⨆ t, x t)) ≤ ∑ t, Real.log (max 1 (x t)) := by
  have h0 (t) : 0 ≤ Real.log (max 1 (x t)) := Real.log_nonneg (le_max_left _ _)
  cases isEmpty_or_nonempty κ
  · simp
  · obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← ht]
    exact Finset.single_le_sum (fun t _ => h0 t) (Finset.mem_univ t)

theorem log_max_one_height_and_sum (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (T : Ext E) {c : dual_algebraic_closure_Q}
    (hc : is_rational_over E c) : finite_support_adelic_weight T (fun v => Real.log (max 1 (v c))) ∧
      T.sum_phi (fun v => Real.log (max 1 (v c))) = finrank ℚ E * ht ![c] := by
  simpa [finite_support_adelic_weight] using (hp.sum E T (Fin 1) ![c] fun i => by simpa using hc).2

theorem base_and_condition_implies_reduction : base_and_condition_implies_result := by
  intro hp value_group_s κ _ a h ha
  obtain ⟨E, _, _, _, T, hE, morphism_evaluation_at_points⟩ := number_field_finite_subset_range hp (Finset.univ.image a)
  have hi (t) : is_rational_over E (a t) := morphism_evaluation_at_points _ (Finset.mem_image_of_mem a (Finset.mem_univ t))
  obtain ⟨-, s1, -, s2, -⟩ := value_group_s E T
  obtain ⟨a1, a2⟩ := (hp.sum E T κ a hi).2
  replace a1 : finite_support_adelic_weight T fun v => Real.log (max 1 (⨆ i, v (a i))) := a1
  obtain ⟨exponential_size_bound, product_le_exponential⟩ := s2 κ _ fun t => (log_max_one_height_and_sum hp T (hi t)).1
  have := (s1 _ _ a1 exponential_size_bound).2.2 0 (fun v => by simpa using log_max_sup_bound _) fun v => log_max_sup_bound _
  rw [a2, product_le_exponential, mul_zero, add_zero, Finset.sum_congr rfl fun t _ => (log_max_one_height_and_sum hp T (hi t)).2, ← Finset.mul_sum] at this
  refine (le_of_mul_le_mul_left this hE).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ h fun t _ => ha t

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

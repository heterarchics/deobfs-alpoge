import Proofs.complexity_height_bounds
import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem uniform_height_bound_conclusion (conditional_select : base_case_property_scheme_height_bounds) (cartan_element_bracket_action : binary_tree.entropy_admissibility) (proj_omega_action : injective_nonzero_galois_stable) (co : local_multiplication_closure_localization_main_results) : delta_bound_property := by
  intro S k K _ _ _ _ D hD v frame_derivative_formula h1 ν n
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := co S k K D hD v frame_derivative_formula ν n
  choose ξ hξ using (conditional_select k K D.X S.s D.b hD.branch).1
  obtain ⟨m1, double_poly_map, implication_chain_7, galois_division_valuation, transfer_integral_closure⟩ := weight_ge_two S.n₀ S.n₁
  have bas := (hD.cell ν).2.2
  let d (w : ℕ) : ℝ := height_bound_valuation_norm_height_bounds v (exponential_weight_set D.Q (D.G ν w)) (wt v D.b D.color_count.ξ w)
  have key (w) (hw : w ∈ weight_set S.n₀ S.n₁) : 1 ≤ d w ∧ (∀ δ, d w ≤ Real.exp δ → witt_congruence_pair v D.X D.b w (D.G ν w) δ) ∧
      (witt_congruence_pair v D.X D.b w (D.G ν w) 0 → d w = 1) := by
    obtain ⟨period_matrix_col0, between_points_inequality⟩ := weight_in_range_bounds hD.low.2.1 hD.low.2.2.1 hw
    obtain ⟨p1, -, p2⟩ := proj_omega_action k K D.X S.s D.b hD.branch S.L w S.M D.Q _ (D.G ν w) (by omega) (hD.submodule_family_from_aux.1.mono between_points_inequality)
      hD.clamped_quantized_step.1 (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (bas w hw))
    obtain ⟨p2, two_pow_le_ack_three⟩ := p2 v
    replace two_pow_le_ack_three := two_pow_le_ack_three frame_derivative_formula h1
    have pos (j) : 0 < wt v D.b D.color_count.ξ w j := (p2 j).elim fun c h => (v.pos h.1).trans_eq h.2.symm
    obtain ⟨-, -, r1, -, r2⟩ := (cartan_element_bracket_action.row_at_label k _ _ (exponential_weight_set D.Q (D.G ν w))).2 v _ fun j => (pos j).le
    obtain ⟨d1, d2⟩ := cartan_element_bracket_action.negative_inner_sum k _ _ v (exponential_weight_set D.Q (D.G ν w)) (wt v D.b D.color_count.ξ w) frame_derivative_formula fun j => (p2 j).imp fun _ h => h.2
    refine ⟨r1, fun δ h => ⟨(bas w hw).2, fun a => ?_⟩, fun h => (d2 fun a => ?_).2⟩
    · obtain ⟨a1, a2⟩ := d1 (r2 (p1 (bas w hw).1) pos) a
      rw [two_pow_le_ack_three]
      exact ⟨a1.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
        a2.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => v.nonneg _))⟩
    · have := h.2 a
      rw [two_pow_le_ack_three, Real.exp_zero, one_mul, one_mul] at this
      exact le_antisymm this.2 this.1
  have e : (D.stab_sup_pi ν).delta v (wt v D.b D.color_count.ξ) =
    Real.log (d 2 * d S.n₀ * d S.n₁ * d (2 * S.n₀ + S.n₁ - 1) * d (2 * S.n₀ + S.n₁ + 1)) := rfl
  have op (t : ℝ) (ht : 0 ≤ t) : (∀ η ∈ special_element_set_scheme_height_bounds_2 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n, ∀ a, v (prod_mk_2 D.X D.b (D.u a) η) ≤ t) ↔
      ∀ a, column_update_ratio v ((D.stab_sup_pi ν).vanishing_step n) ((D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n) ((D.stab_sup_pi ν).p a) ≤ t := by
    have lin (a) (c : Fin (dim S.g 2) → k) : prod_mk_2 D.X D.b (D.u a) (∑ i, c i • D.G ν 2 i) = ∑ i, c i * (D.stab_sup_pi ν).p a i := by
      rw [← hξ _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (bas 2 m1) i)), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hξ _ _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (bas 2 m1) i)]; rfl
    have o := (cartan_element_bracket_action.value_group_threshold_2 k _ _ v _ _ frame_derivative_formula c1).2 c2
    refine ⟨fun h a => (o _ t ht).mp fun c hc => lin a c ▸ h _ ((matrix_divisibility_implies_subspace_preservation _).mpr ⟨c, hc, rfl⟩) a, fun h η hη a => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (matrix_divisibility_implies_subspace_preservation η).mp hη
    exact lin a c ▸ (o _ t ht).mpr (h a) c hc
  have ceiling_quotient_formula := (key _ m1).1
  have degree_formula_local_embedding_approximation := (key _ double_poly_map).1
  have unit_shift_lemma := (key _ implication_chain_7).1
  have pair_four_eq_neg_2 := (key _ galois_division_valuation).1
  have pair_five_eq_inv := (key _ transfer_integral_closure).1
  have step_2a5_reduction {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
      a₁ ≤ a₁ * (a₂ * a₃ * (a₄ * a₅)) := le_mul_of_one_le_right (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₂ h₃) (one_le_mul_of_one_le_of_one_le h₄ h₅))
  have t0 : (0 : ℝ) < max 1 (⨆ a, column_update_ratio v ((D.stab_sup_pi ν).vanishing_step n) ((D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n) ((D.stab_sup_pi ν).p a)) :=
    lt_max_of_lt_left one_pos
  refine ⟨e ▸ Real.log_nonneg (by linarith [step_2a5_reduction ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv]), Real.log_nonneg (le_max_left _ _),
    fun δ hδ => ⟨(hD.cell ν).1, fun w hw => (key w hw).2.1 _ (le_trans ?_ (Real.exp_le_exp.mpr hδ)),
    (op _ (Real.exp_pos _).le).mpr fun a => ?_⟩, fun θ hθ h => ⟨?_, ?_⟩⟩
  · rw [e, Real.exp_log (by positivity)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [by linarith [step_2a5_reduction ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv], by linarith [step_2a5_reduction degree_formula_local_embedding_approximation ceiling_quotient_formula unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv], by linarith [step_2a5_reduction unit_shift_lemma degree_formula_local_embedding_approximation ceiling_quotient_formula pair_four_eq_neg_2 pair_five_eq_inv],
      by linarith [step_2a5_reduction pair_four_eq_neg_2 degree_formula_local_embedding_approximation unit_shift_lemma ceiling_quotient_formula pair_five_eq_inv], by linarith [step_2a5_reduction pair_five_eq_inv degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 ceiling_quotient_formula]]
  · rw [coefficient_bundle.root_element, Real.exp_log t0]
    exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl)
  · rw [e, (key _ m1).2.2 (h.of_target _ m1), (key _ double_poly_map).2.2 (h.of_target _ double_poly_map), (key _ implication_chain_7).2.2 (h.of_target _ implication_chain_7),
      (key _ galois_division_valuation).2.2 (h.of_target _ galois_division_valuation), (key _ transfer_integral_closure).2.2 (h.of_target _ transfer_integral_closure)]
    simp
  · rw [coefficient_bundle.root_element, Real.log_le_iff_le_exp t0]
    exact max_le (Real.one_le_exp hθ) (Real.iSup_le ((op _ (Real.exp_pos _).le).mp h.op) (Real.exp_pos _).le)

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup

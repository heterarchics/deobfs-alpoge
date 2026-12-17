import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable {T : bounded_height_framework.problem_data} {s : ultrafilter_limit_structure_reduction_valuation_roth} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem local_field_structure.local_weight_nonpositive (L : local_field_structure T s m dp w ε) {r : bounded_height_framework.rule_2 T.ι T.V} (hr : r ∈ T.rules)
    {f : bounded_height_framework.rule_entry T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.scaled_chain_ratio_function r f S S' ≤ 0 := by
  have h0 : valued_lattice.rel S S' = 0 := by simp [valued_lattice.rel, inf_eq_left.mpr h]
  simpa [h0] using L.upper_bound_sieve_tower_construction r hr f hf S S'

theorem main_result_66 : main_bound_chain_1 := by
  intro intro_var _ h_intro_72 h_3 x_extra_var h_main_hypothesis_8 h_extra_33 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.nilpotent_part_in_domain
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have h_seven_m_sq_le : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : boolean_formula (cone_small_valuation T) := G.ultrafilter_limit_structure_reduction_valuation_roth.M T.dep s (V := valuation_ring_structure T)
  set O : boolean_formula (cone_small_valuation T) := G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound T.dep s (V := valuation_ring_structure T)
  set Y : boolean_formula (cone_small_valuation T) := .atom (G.ultrafilter_limit_structure_reduction_valuation_roth.of_target T.dep s ((r.z, true) : valuation_ring_structure T) {f.ϖ} r.θ)
  set Y' : boolean_formula (cone_small_valuation T) := .atom (G.ultrafilter_limit_structure_reduction_valuation_roth.of_target T.dep s (0 : valuation_ring_structure T) {f.ϖ} (f.g + r.θ))
  have h_free_eval : ((M ⊓ Y) ⊔ O).holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T (some r.z) a) :=
    h_intro_72 T s m hH r.z {f.ϖ} r.θ ((h_extra_33 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have a_in_o : ((M ⊓ Y') ⊔ O).holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T none a) :=
    h_3 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((h_main_hypothesis_8 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : expression_node_count (M ⊓ Y) + expression_node_count O ≤ w := by
    have h : expression_node_count (M ⊓ Y) + expression_node_count O ≤ 7 * m ^ 2 * 1 := x_extra_var T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have over_spec_of : expression_node_count M + expression_node_count Y' ≤ w := by
    have h : expression_node_count M + expression_node_count Y' + expression_node_count O ≤ 7 * m ^ 2 * 1 :=
      x_extra_var T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have card_sigma_le_bound := intro_var T s m dp w ε L hε (some r.z) (M ⊓ Y) O h_free_eval.1 h_free_eval.2 sZ
  have card_sigma_product_le_bound := intro_var T s m dp w ε L hε none M Y' a_in_o.1.1 a_in_o.1.2 over_spec_of
  have con : L.scaled_chain_ratio_function r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.sup_subadditivity_sieve_tower_construction r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.inf_subadditivity r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have f_j_in_trivial_submodule := L.triangle_inequality_sieve_tower_construction_2 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have conjugation_zeros_lower_entry := L.triangle_inequality_sieve_tower_construction_2 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.local_weight_nonpositive hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.local_weight_nonpositive hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.local_weight_nonpositive hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.local_weight_nonpositive hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [boolean_formula.eval_inf, boolean_formula.eval_sup] at card_sigma_le_bound card_sigma_product_le_bound split meet
  have eps_le_scaled : ε ≤ w * ε := by nlinarith
  show L.scaled_chain_ratio_function r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end bounded_height_framework.E.local_field_graph_evaluation

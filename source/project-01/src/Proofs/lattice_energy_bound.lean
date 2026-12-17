import Proofs.rule_evaluation_approx_bound
import Proofs.list_sum_bound_chain
import Proofs.lattice_relation_instance
import Proofs.local_weight_bound
import Proofs.psi_lower_bound_instance
import Proofs.submodule_rank_bounds
import Proofs.matroid_norm_bound
import Proofs.lattice_eval_bounds
import Proofs.tree_evaluation_bound
import Proofs.graph_evaluation_bounds
import Proofs.bounded_rule_values

namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E bounded_height_framework_2.E.local_field_graph_evaluation
open entropy_decomposition_determinant.module_map_teichmuller (ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable {T : problem_data} {s : ultrafilter_limit_structure_reduction_valuation_roth} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {A : Type} [Fintype A]

theorem energy_bound (L : local_field_structure T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : valid_induction_hypothesis T s m) (factorial_smul_divided_power : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : encoding_function_type W T.n) (Z : A → product_finite_type → ZMod (p ^ T.n)) (wr : G.dimension_parameters T.dep → A → witt_vector_over_Zp p) (σ : ℝ)
    (Y : T.V → T.ι → witt_vector_over_Zp p) (hY : Y T.o = 0)
    (val_approximation : ∀ x ∈ feasible_set_def T s, |valued_lattice.val (x.eval L.val) -
      valued_lattice.val ((x.map (G.step_data_transference_main.map fun v : valuation_ring_structure T => Y v.1)).eval (step_map_x ξ Z wr σ))| ≤
        expression_node_count x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.length_bound_condition T (fun x x' => valued_lattice.rel (eval_step_composition ξ Z wr σ s Y x) (eval_step_composition ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have intro_var := approximation_transfer_3.psi_implies_io_instance approximation_transfer_3.psi_lower_bound_instance
  have operator_sum_decomp := main_result_109 intro_var m_bound_membership_result up_atom_preserves_bound_result up_preserves_bound_result weight_growth_bound_instance rule_rank_bound_instance approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds
  have hPl := instance_local_field_graph_evaluation intro_var operator_sum_decomp up_preserves_bound_result up_atom_preserves_bound_result weight_growth_bound_instance rule_rank_bound_instance approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds approximation_transfer_3.rule_conclusion_evaluation_bound
  have hR := main_bound_chain_three hPl approximation_transfer_3.psi_lower_bound_instance up_preserves_bound_result up_atom_preserves_bound_result weight_growth_bound_instance approximation_transfer_3.up_eval_leq_M_eval_graph_evaluation_list_bounds
    approximation_transfer_3.M_eval_leq_single_graph_evaluation_list_bounds rule_rank_bound_instance approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds approximation_transfer_3.rule_conclusion_evaluation_bound
  have hrd := rule_evaluation_approximation_bound L hH hε le_rfl ξ Z wr σ Y hY val_approximation
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have h_sum_filter := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, h_diag_bound_2, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨moller_character_formula, moller_column_decomposition⟩ := factorial_smul_divided_power r hr f hf
    obtain ⟨hg0, hgk, -⟩ := intertwining_structured_decomposition_partition_3 f hf
    exact ⟨mul_nonneg moller_character_formula hg0, (mul_le_mul moller_column_decomposition hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨valuation_compat_3, hC⟩ :=
    bounded_list_sum_range_proved r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, norm_inv_two_real_le_one⟩ := hrd r hr
  have ht := weighted_sum_perturbation_bound_holds r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => valued_lattice.rel (eval_step_composition ξ Z wr σ s Y r.S) (eval_step_composition ξ Z wr σ s Y f.P))
    (fun f => valued_lattice.rel (eval_step_composition ξ Z wr σ s Y r.S)
      (eval_step_composition ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (valued_lattice.rel (eval_step_composition ξ Z wr σ s Y r.S) (eval_step_composition ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 norm_inv_two_real_le_one h_sum_filter
  exact ht.trans (add_le_add le_rfl (numeric_error_bound_inequality_holds T.k m _ r.γ s.N hk hH.k hH.nilpotent_part_in_domain valuation_compat_3 hC h_diag_bound_2 h_assumption_2))

end bounded_height_framework_2.algebraic_number_theory_minkowski

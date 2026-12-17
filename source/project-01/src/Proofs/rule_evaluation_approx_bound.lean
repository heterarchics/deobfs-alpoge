import Proofs.evaluation_map_composition
import Proofs.evaluation_approximation_bound
import Proofs.list_sum_monotone_bound
import Proofs.valuation_perturbation_bounds
import Proofs.matroid_norm_bound
import Proofs.submodule_rank_bounds
import Proofs.graph_evaluation_bounds

namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E bounded_height_framework_2.E.local_field_graph_evaluation
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable {T : problem_data} {s : ultrafilter_limit_structure_reduction_valuation_roth} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {A : Type} [Fintype A]

theorem rule_evaluation_approximation_bound (L : local_field_structure T s m dp w ε) (hH : valid_induction_hypothesis T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : encoding_function_type W T.n) (Z : A → product_finite_type → ZMod (p ^ T.n))
    (wr : G.dimension_parameters T.dep → A → witt_vector_over_Zp p) (σ : ℝ) (Y : T.V → T.ι → witt_vector_over_Zp p) (hY : Y T.o = 0)
    (val_approximation : ∀ x ∈ feasible_set_def T s, |valued_lattice.val (x.eval L.val) -
      valued_lattice.val ((x.map (G.step_data_transference_main.map fun v : valuation_ring_structure T => Y v.1)).eval (step_map_x ξ Z wr σ))| ≤
        expression_node_count x * ε) :
    ∀ r ∈ T.rules,
      |valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          valued_lattice.rel (eval_step_composition ξ Z wr σ s Y r.S) (eval_step_composition ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P) -
          valued_lattice.rel (eval_step_composition ξ Z wr σ s Y r.S) (eval_step_composition ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          valued_lattice.rel (eval_step_composition ξ Z wr σ s Y r.S)
            (eval_step_composition ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, h_rules_length_le⟩ := approximation_transfer_3.elementary_result_placeholder weight_growth_bound_instance up_preserves_bound_result up_atom_preserves_bound_result rule_rank_bound_instance approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds T s m hH
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ x ∈ feasible_set_def T s, (expression_node_count x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : galois_setting (move_type T.ι T.V)), up T s b u ∈ feasible_set_def T s →
      (up T s b u ⊓ up T s b' u') ∈ feasible_set_def T s →
      |valued_lattice.rel (L.ev T b u) (L.ev T b' u') -
          valued_lattice.rel (eval_step_composition ξ Z wr σ s Y u) (eval_step_composition ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [evaluation_identity_via_map_composition ξ Z wr σ s Y hY b u, evaluation_identity_via_map_composition ξ Z wr σ s Y hY b' u']
    exact (lattice_val_relative_continuity _ _ _ _ (w * ε) (w * ε) ((val_approximation _ h₁).trans (log_height_upper_bound_height_bounds_and_monotonicity _ h₁))
      ((val_approximation _ h₂).trans (log_height_upper_bound_height_bounds_and_monotonicity _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, intertwining_structured_decomposition_partition_3⟩ := h_rules_length_le r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (intertwining_structured_decomposition_partition_3 f hf).1, key _ _ _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2⟩⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski

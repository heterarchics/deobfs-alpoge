import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework_2.E.local_field_graph_evaluation.approximation_transfer_3
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem evaluation_approximation_bound_graph_evaluation_list_bounds (h_eval_eq_21 : eval_agrees_mod_pn_local_field_graph_evaluation_2) (h_is_open_w : up_set_bounded_and_closed) (main_result_ref : lattice_val_rel_continuity_local_field_graph_evaluation_2) {T : bounded_height_framework_2.problem_data} {s : ultrafilter_limit_structure_reduction_valuation_roth} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : local_field_structure T s m dp w ε) (hH : valid_induction_hypothesis T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n)
    (σ : ℝ) (E : G.dimension_parameters T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_nonvanishing_frame : L.simultaneous_approximation_property_sieve_bilinear_intersection_axioms T (feasible_set_def T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : galois_setting (bounded_height_framework_2.move_type T.ι T.V)) (h₁ : up T s b u ∈ feasible_set_def T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ feasible_set_def T s) :
    |valued_lattice.rel (L.ev T b u) (L.ev T b' u') - valued_lattice.rel (G.eval_mod_p s ζ E σ y' u) (G.eval_mod_p s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have evaluate_at_infty := (h_is_open_w T s m hH).1
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ x ∈ feasible_set_def T s, (expression_node_count x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (evaluate_at_infty x hx).2 hw) hε
  have e₁ := le_trans (h_nonvanishing_frame _ h₁) (log_height_upper_bound_height_bounds_and_monotonicity _ h₁)
  have e₂ := le_trans (h_nonvanishing_frame _ h₂) (log_height_upper_bound_height_bounds_and_monotonicity _ h₂)
  rw [h_eval_eq_21 T s p W ζ σ E y' hy b u, h_eval_eq_21 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (main_result_ref (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm

theorem trivial_conclusion_from_main_hypotheses : main_theorem_hypotheses_local_field_graph_evaluation := by
  intro h_eval_eq_21 h_is_open_w main_result_ref T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy h_nonvanishing_frame r hr
  have hmem := (h_is_open_w T s m hH).2.2 r hr
  have key := evaluation_approximation_bound_graph_evaluation_list_bounds h_eval_eq_21 h_is_open_w main_result_ref L hH hε hw ζ σ E y' hy h_nonvanishing_frame
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end bounded_height_framework_2.E.local_field_graph_evaluation.approximation_transfer_3

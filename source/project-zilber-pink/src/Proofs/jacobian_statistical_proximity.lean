module
public import Proofs.weighted_integral_cone

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem tower_statistical_proximity (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J J' : w.field_sieve_data sc q a)
    {X X' : saturation_set → ZMod q} (hX : proper_analytic_action_data X) (hX' : proper_analytic_action_data X') {Γ : Type} [Fintype Γ]
    (f : ZMod q → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    fin_sum_inclusion (J.Y X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X)) ≤ fin_sum_inclusion (J'.Y X') (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X')) + 40 * sc.e * √sc.T := by
  have homogeneous_component_preserved_under_move : fin_sum_inclusion (J.Y X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X)) = fin_sum_inclusion (J.Y X') (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X')) :=
    Eqv.invariant_2 (x := J.Y) (y := fun E : saturation_set → ZMod q => gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ E)) J.eqv
      (fun g E hE => W_equivariance g (hE.1.comp f)) hX' hX
  have hpr : probability_x (fun ω => inv_apply_2 X' ω ≠ inv_apply_2 X' ω) ≤ sc.τ / 2 := by
    have h0 : probability_x (fun ω => inv_apply_2 X' ω ≠ inv_apply_2 X' ω) = 0 := by simp [probability_x]
    rw [h0]; linarith [sc.tau_positive]
  have hdist : dist (J.Y X') (J'.Y X') ≤ 20 * sc.e := main_construction_data_additive_combinatorics_sieve.field_sieve_data.y_distance_bound_low_disagreement w J J' hX' hX' hpr
  have hH : H (f ∘ X') ≤ sc.T := by
    have h1 : H (f ∘ X') ≤ H X' := entropy_deterministic_map hX'.1 (fun ω ω' h => by simp [Function.comp, h])
    rw [hX'.H, ZMod.card] at h1
    exact h1.trans J.log_q_le_t
  have valuation_subring_integral : 0 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_red : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_W_eq_H (hX'.1.comp f)]
    exact Real.sqrt_le_sqrt hH
  have hsub : |fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X')) (J.Y X') - fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X')) (J'.Y X')| ≤
      p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X')) * dist (J.Y X') (J'.Y X') := cross_inner_product_approx _ _ _
  rw [hermitian_trace_form_symmetric (gamma_condition _ _) (J.Y X'), hermitian_trace_form_symmetric (gamma_condition _ _) (J'.Y X')] at hsub
  have he : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have H_product_rule : p_adic_norm_formula (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X')) * dist (J.Y X') (J'.Y X') ≤ √sc.T * (20 * sc.e) :=
    mul_le_mul h_red hdist dist_nonneg hs
  have := (le_abs_self _).trans hsub
  rw [homogeneous_component_preserved_under_move]
  nlinarith [mul_nonneg he hs]

end additive_combinatorics_sieve

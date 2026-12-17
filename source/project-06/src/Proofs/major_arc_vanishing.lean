import Proofs.witt_vector_truncation_2
import Proofs.schwarz_lemma_p_adic

open MvPolynomial
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions hilbert_nullstellensatz_core

theorem major_arc_vanishing_criterion (h₁ : witt_truncation_evaluation.evaluation_commutes_with_truncation) (h₂ : witt_truncation_evaluation.norm_bound_preservation) (h₃ : witt_truncation_evaluation.valuation_bound_preservation_witt_truncation_evaluation) {B : ℕ → ℕ → ℕ → ℕ}
    (clamped_quantized_step : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ _ (int_to_witt_vector p _ ω) 1 θ) → Q = 0) :
    parameterized_paulson_type B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn h_stabilizer_3 hθ hN hQ hω z
  refine ideal_membership_iff_vanishing_derivatives.2 fun I _ => ?_
  have total_coeff_degree : D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 N := mem_closed_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hQ) a ha).trans (sub_le_self _ (finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (tree_truncation_data.iterated_frobenius (fun l => n - dep l) fun l => eval (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω) (Ξ l)) 1 θ :=
    fun ω h => mem_open_superlevel_iff.2 fun a ha => by
      have h1 := mem_open_superlevel_iff.1 (derivative_reduces_weight I (hω ω h)) a ha
      have h2 : degree_2 p (indicator_function_graded_ideal_witt_constructions T) a ≤ degree_2 p 1 a := weighted_sum_monotone_in_weights (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp) a
      linarith
  have h0 := clamped_quantized_step d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn h_stabilizer_3 total_coeff_degree)
    fun ω h => h₃ p _ ι dep d n Ξ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds

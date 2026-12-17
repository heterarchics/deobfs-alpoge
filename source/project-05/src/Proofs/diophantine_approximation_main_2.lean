module
public import Proofs.witt_vector_divisibility_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V (ring_hom_from_pq)

def main_diophantine_approximation_statement_diophantine_approximation_main_4 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (k d a E : ℕ)
  (μ : Type) [Fintype μ] [DecidableEq μ] (mon : μ → σ →₀ ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ), 0 < ρ → ρ ≤ 1 →
  number_field_data_structure_number_field_p_adic_transfer_2 den num k ρ J c z τ M →
  (∀ b : μ → 𝓞 F, (∀ i, log_house (b i) ≤ r * J) → ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0) →
  ∃ (x : variable_index_type_number_field_p_adic_transfer α β μ → 𝓞 F) (w : ℕ), (∀ l, x (.inl l) = z l) ∧
    (∀ q, eval x (constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0) ∧
    x (.inr (.inl 1)) = x (.inr (.inl 0)) * ring_hom_from_pq c (z ∘ .inl) den ∧
    x (.inr (.inl 2)) = z (.inl u) ^ a * x (.inr (.inl 1)) ^ E ∧ x (.inr (.inl 3)) = w ∧ 0 < w ∧
    x (.inr (.inl 0)) ≠ 0 ∧ (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det ≠ 0 ∧
    (∀ l, log_house (x l) ≤ C * J) ∧ Real.log w ≤ (r + C) * J ∧
    (∀ b j, log_house (x (.inr (.inr (.inr (b, j, true))))) ≤ Real.log w - r * J / 2 + C * discr_log_bound_height_bound_monomial_system F) ∧
    d * log_house (x (.inr (.inl 1))) ≤ negation_vector (Algebra.norm ℤ (x (.inr (.inl 1)))) + C * discr_log_bound_height_bound_monomial_system F ∧
    log_house (x (.inr (.inl 1)) * ring_hom_from_pq c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det) ≤ C * J ∧
    ∀ q, ((constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤ C ∧
      ∀ m, log_house ((constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ C * ρ * J

def pointwise_hypotheses_implies_main : Prop :=
  height_function_axioms_number_field_p_adic_transfer_2 → matrix_invertibility_bound_number_field_p_adic_transfer → specialized_polynomial_coefficient_bound → bounded_element_existence_diophantine_approximation_main_4 → eval_specialize_eq_map_eval → main_diophantine_approximation_statement_diophantine_approximation_main_4

def global_hypotheses_implies_conclusion : Prop := height_function_axioms_number_field_p_adic_transfer_2 → product_formula_vanishing → main_divisibility_bound → specialized_polynomial_coefficient_bound →
  main_diophantine_approximation_statement_diophantine_approximation_main_4 → monomial_sum_coefficients → witt_eval_coeff_zero_commute → norm_product_nonzero_coeff_mod_p → eval_specialize_eq_map_eval → composite_hypothesis_structure_bivariate_transcendence_valuation

theorem main_theorem_diophantine_approximation_main_4 (form : monomial_sum_coefficients) (coeff : norm_product_nonzero_coeff_mod_p) (h_specialize_commute : map_specialize_commute_diophantine_approximation_main_4_2)
    (sorted_perm_weighted_bound : main_implication_diophantine_approximation_main_4) (hcoeff_2 : eval_specialize_eq_map_eval) (witt_denominator_power : witt_eval_coeff_zero_commute)
    (update_linear_combination : main_implication_chain_diophantine_approximation_main_4) (point : pointwise_hypotheses_implies_main) (parts : global_hypotheses_implies_conclusion) : combined_implication_chain_to_main :=
  fun f_is_additive wide algebra short bound theorem_b_approximate_element_in_ideal =>
    parts f_is_additive wide (update_linear_combination algebra coeff h_specialize_commute hcoeff_2) bound
      (point f_is_additive short bound (sorted_perm_weighted_bound f_is_additive theorem_b_approximate_element_in_ideal) hcoeff_2) form witt_denominator_power coeff hcoeff_2

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation

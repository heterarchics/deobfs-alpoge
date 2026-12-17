import Proofs.diophantine_approximation_chain

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_6
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.number_field_p_adic_transfer (submodule_approximation_condition_number_field_p_adic_transfer_2)

def hilbert_nullstellensatz_condition : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : variable_index_type_number_field_p_adic_transfer α β μ → witt_vector_over_Zp p,
      Witt_vector_vanishing_condition p n 3 k' x (constraint_polynomial_system_number_field_p_adic_transfer den num e E mon) (variable_selection_map u) (coefficient_sequence a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def frobenius_witt_vector_properties : Prop := combined_conclusion_height_bound_roth_theorem → hilbert_nullstellensatz_condition

end bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_6

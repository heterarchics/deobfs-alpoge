module
public import Proofs.mollifier_step_functions
import Proofs.indicator_expectation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ : Type}

theorem product_approximation_split [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    {V : product_finite_type → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (analyticity_hyp : ∀ A : Finset (Γ × Δ), probability_x (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : product_finite_type → Γ} (h_box_reduction : uniform_random_variable Ê) (h₀ : probability_x (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : product_finite_type → Δ, uniform_random_variable (shifted_pair Ê Z) ∧ probability_x (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ :=
  finite_probability_expectation.existence_of_approximate_second_coordinate hV analyticity_hyp h_box_reduction h₀

theorem injection_density_bound {α : Type} [Fintype α] [Fintype Γ] [DecidableEq Γ] {T : product_finite_type → α} (hT : uniform_random_variable T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    probability_x (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + probability_x (fun o => T o ∉ G) :=
  finite_probability_expectation.injective_map_image_bound hT φ hφ hc A

end additive_combinatorics_sieve

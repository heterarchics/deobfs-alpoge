module
public import Proofs.product_entropy_bounds
public import Proofs.conditional_expectation_decomp

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.conditional_independence_equality_2
open Finset Real

variable {Ω α α' β γ : Type}

theorem conditional_independence_equality (hL : entropy_axioms) {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (map_eq_target : μ.y_determines_x Y Z) (morphism_eq_z : μ.y_determines_x Z Y) : μ.conditional_entropy_entropy_mutual_information_fundamentals X Y = μ.conditional_entropy_entropy_mutual_information_fundamentals X Z :=
  le_antisymm ((hL μ X Z Y hμ).2.2.2.1 map_eq_target) ((hL μ X Y Z hμ).2.2.2.1 morphism_eq_z)

theorem pushforward_pair_swap (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (X' : Ω → α') (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (X ω, X' ω)) Y = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (X' ω, X ω)) Y := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  congr 1
  exact (expectation_decomposition_and_injectivity.pushforward_injective_invariance_fiber_counting_and_pushforward μ (fun ω => ((X' ω, X ω), Y ω))
    (f := fun p : (α' × α) × β => ((p.1.2, p.1.1), p.2)) fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)

theorem conditional_independence_swap_conditional_independence_equality (hL : entropy_axioms) {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (X' : Ω → α')
    (Y : Ω → β) (h₁ : μ.y_determines_x (fun ω => (Y ω, X ω)) X') (h₂ : μ.y_determines_x (fun ω => (Y ω, X' ω)) X) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y = μ.conditional_entropy_entropy_mutual_information_fundamentals X' Y := by
  have e₁ := (hL μ X Y X' hμ).2.2.2.2.2
  have e₂ := (hL μ X' Y X hμ).2.2.2.2.2
  have z₂ : μ.conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, X' ω)) = 0 := (hL μ X (fun ω => (Y ω, X' ω)) X hμ).2.2.2.2.1 h₂
  have z₁ : μ.conditional_entropy_entropy_mutual_information_fundamentals X' (fun ω => (Y ω, X ω)) = 0 := (hL μ X' (fun ω => (Y ω, X ω)) X' hμ).2.2.2.2.1 h₁
  have hs := pushforward_pair_swap μ X X' Y
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.conditional_independence_equality_2

module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_sumset_definitions
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ α β γ : Type}

def entropy_like_function (p : ℝ) : ℝ := p - p * Real.log p

def tail_measure_sum (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) (R : ℝ) : ℝ :=
  μ₁.measure_of_event (fun ω => R < |(X ω : ℝ)|) + μ₂.measure_of_event (fun ω => R < |(Y ω : ℝ)|)

def conditional_entropy_sum (μ : finitely_supported_weighted_measure Ω₁) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (R : ℝ) : ℝ :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l) *
    entropy_like_function (μ.measure_of_event (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.measure_of_event (fun ω => lam ω = l))

def sumset_balance_condition (ε : ℝ) (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ) : Prop :=
  μ₁.is_probability_measure_entropy_mutual_information_fundamentals ∧ μ₂.is_probability_measure_entropy_mutual_information_fundamentals ∧
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.measure_of_event (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.measure_of_event fun ω => lam ω = l) ∧
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.measure_of_event (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.measure_of_event fun ω => mu ω = l) ∧
  (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_sumset_definitions

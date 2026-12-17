module
public import Proofs.sumset_productset_bound
public import Proofs.iterated_power_growth_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Module diophantine_approximation_height_bounds
open scoped Pointwise Classical

def sum_product_estimate_conjecture (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def higher_moment_bound_conjecture (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(h_folded_sumset h A) : ℝ) (#(h_folded_productset h A) : ℝ)

def specific_sum_product_conjecture : Prop := sum_product_estimate_conjecture fun d n => sub_fin_succ 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def specific_moment_bound_conjecture : Prop := higher_moment_bound_conjecture fun h d n => sub_fin_succ 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity

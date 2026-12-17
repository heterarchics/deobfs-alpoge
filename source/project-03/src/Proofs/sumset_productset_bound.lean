module
public import Mathlib

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Module
open scoped Pointwise Classical

def entropy_axioms_and_sumset_bounds : Prop := ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ N₀ : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-η) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-η) < #(A * C)

def h_folded_sumset {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def h_folded_productset {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

def manin_musat_sumset_productset_bound : Prop := ∀ (h d : ℕ) (ε : ℝ), 2 ≤ h → 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(h_folded_sumset h A) : ℝ) (#(h_folded_productset h A) : ℝ)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds

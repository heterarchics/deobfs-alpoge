module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace linear_disjointness_fubini
open MeasureTheory
open scoped ENNReal

def simultaneous_subalgebra_homomorphism_extension_linear_disjointness_fubini_2 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra dual_algebraic_closure_Q (E j)]
  (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (i : ∀ j, E j →ₐ[dual_algebraic_closure_Q] F) (R : ∀ j, Subalgebra dual_algebraic_closure_Q (E j)) (C : Type)
  [CommRing C] [Algebra dual_algebraic_closure_Q C], dual_independent_adjoin i → ∀ ρ : ∀ j, R j →ₐ[dual_algebraic_closure_Q] C,
    ∃ ρ' : Algebra.adjoin dual_algebraic_closure_Q (⋃ j, i j '' (R j : Set (E j))) →ₐ[dual_algebraic_closure_Q] C,
      ∀ j (r : R j) (h : i j r ∈ Algebra.adjoin dual_algebraic_closure_Q (⋃ j, i j '' (R j : Set (E j)))), ρ' ⟨i j r, h⟩ = ρ j r

def fubini_product_integral : Prop := ∀ (J : Type) [Fintype J] (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (f : J → (Fin g → ℂ) → ℝ≥0∞), (∀ j, ∫⁻ w, f j w < ∞) →
    ∫⁻ z : Fin G → ℂ, ∏ j, f j (fun k => z (e.symm (j, k))) = ∏ j, ∫⁻ w, f j w

end linear_disjointness_fubini
end bounded_height_framework_2.gaussian_theta_transformations.Dual

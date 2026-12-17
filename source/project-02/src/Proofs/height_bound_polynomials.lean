import Proofs.uniform_height_bound_4

noncomputable section

open NumberField Height Module MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2

def nonzero_solution_implies_nonvanishing_jacobian {R : Type} [CommRing R] (G : MvPolynomial (Fin 3) R) : Prop := ∀ (L : Type) [Field L] (ρ : R →+* L)
  (x : Fin 3 → L), G.eval₂ ρ x = 0 → (∀ i, (pderiv i G).eval₂ ρ x = 0) → x = 0

def height_bound_for_homogeneous_polynomial_zeros (δ r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (G : MvPolynomial (Fin 3) F) (x : Fin 3 → F), G.IsHomogeneous δ → nonzero_solution_implies_nonvanishing_jacobian G → eval x G = 0 →
    (δ - 3 : ℝ) * logHeight x ≤ (3 * (δ - 1) ^ 2 - 1 + ε) * logHeight (fun m : G.support => G.coeff m) +
      (1 + ε) * Real.log |(NumberField.discr F : ℝ)| + B

def log_height_bound_for_roots_field_extension_valuation : Prop := ∀ δ r : ℕ, 3 ≤ δ → ∀ ε > (0 : ℝ), ∃ B : ℝ, height_bound_for_homogeneous_polynomial_zeros δ r ε B

def explicit_height_bound_with_ackermann : Prop := ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → height_bound_for_homogeneous_polynomial_zeros δ s (1 / (s + 1)) (ack 20 (s + 5))

def finitely_many_exceptional_places : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  smooth_subalgebra_with_pole_count g A → {w : FinitePlace F | ¬ height_bounds_product_formula g A w.1}.Finite

end bounded_height_framework.height_bound_conjectures_2

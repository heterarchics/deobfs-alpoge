module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.pth_power_valuation

open Module Polynomial
open scoped NNReal

def dual_def_x : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (s : ultrametric_data) (v : Valuation F ℝ≥0) (p : ℕ) (y : F)
  (β : ℕ → dual_algebraic_closure_Q) (u : E), 0 < p → dual_place_compatibility s (v.comap (algebraMap E F)) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap dual_algebraic_closure_Q F (β j) * y ^ j = algebraMap E F u →
  (∀ x : F, ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) →
  (∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
    Finset.univ.sup fun j => v (algebraMap E F (a j))) →
  dual_place_compatibility s v

def dual_def_2 : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (v : Valuation F ℝ≥0) (g p : ℕ) (T : Fin g → E)
  (i : Fin g) (y : F) (β : ℕ → dual_algebraic_closure_Q), dual_kaehler_jacobian_transcendence → FiniteDimensional E F →
  matrix_submodule_retraction (v.comap (algebraMap E F)) T → v y ≤ 1 → (∀ j < p, v (algebraMap dual_algebraic_closure_Q F (β j)) ≤ 1) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap dual_algebraic_closure_Q F (β j) * y ^ j = algebraMap E F (T i) →
  (∀ x : F, v x ≤ 1 → ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ) ∧
    ∀ j, v (algebraMap E F (a j)) ≤ 1) →
  matrix_submodule_retraction v (Function.update (algebraMap E F ∘ T) i y)

end bounded_height_framework_2.gaussian_theta_transformations.Dual.pth_power_valuation

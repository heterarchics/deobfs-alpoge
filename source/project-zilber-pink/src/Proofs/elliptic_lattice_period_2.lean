import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.matrix_content_modular_forms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.elliptic_curve_lattice_period

noncomputable section

def bounded_log_height_conjecture_elliptic_curve_lattice_period : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : F,
    Real.log ‖(x : ℂ)‖ ≤ (Module.finrank ℚ F : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x

def square_root_field_extension : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ r : ℂ, r ^ 2 ∈ F →
    ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ r ∈ F' ∧ FiniteDimensional ℚ F' ∧
      Module.finrank ℚ F' ≤ 2 * Module.finrank ℚ F

def period_pair_lattice_multiplication : Prop :=
  ∀ (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), abc_analytic_foundation.J.unit_coefficient_in_valuation_ring g → 0 < g.det →
    β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ →
    β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ →
      ∃ w : ℂ, ∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def log_bound_inequality_elliptic_curve_lattice_period : Prop :=
  ∀ x : ℝ, 1 ≤ x → Real.log (6 * x) ≤ 8 * x ^ ((1 : ℝ) / 4)

end

end abc_analytic_foundation.G.elliptic_curve_lattice_period

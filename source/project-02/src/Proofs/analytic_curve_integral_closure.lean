import Proofs.hahn_basis_data
import Proofs.dynamical_system_quotients

noncomputable section

open Metric Set Filter Topology
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {X : Type} {n g : ℕ}

def step_function_structure_matrix_step_filtration_foundations.smooth_homogeneous {R : Type} [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  Function.Injective ρ → IsIntegrallyClosed (C.map ρ).ring

def full_reduction_structure_axioms (C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g) (N : ℕ) (e : ℤ) (C' : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C' s).c j w) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (C' s).cardinality_delta_norm_bounds = (C' 0).cardinality_delta_norm_bounds ∧ (C' s).good_hypotheses) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((C (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (C (s ^ N)).matroid_isomorphism (C' s) (s ^ e) (Φ s)

def parametrized_degeneration [TopologicalSpace X] (U : structure_with_polynomial_data X n) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (ψ θ : X → ℝ) : Prop := ∀ σ, U.power_series_interpolation_condition σ →
  (∃ N e C', full_reduction_structure_axioms (C ∘ σ) N e C' ∧ ¬ (C' 0).axiomatic_witness_structure ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (-e / N) ∧
    (e = 0 → IsIntegrallyClosed (C' 0).ring → log_growth_condition_height_bound_conjectures_3 σ θ 0)) ∧
  (log_growth_condition_height_bound_conjectures_3 σ θ 0 → ∃ N C', full_reduction_structure_axioms (C ∘ σ) N 0 C' ∧ IsIntegrallyClosed (C' 0).ring)

def main_conjecture : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : step_function_structure_matrix_step_filtration_foundations R g),
  0 < g → C.good_hypotheses → C.smooth_homogeneous → ∃ h ≠ (0 : R), ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n)
    (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) → (∀ x, ρ x h ≠ 0) → IsPreconnected U.Ω →
    parametrized_degeneration U (fun x => C.map (ρ x)) ψ θ → ∃ A : dynamical_system_data X, A.meromorphic_order_bound U ψ ∧ A.trivial_order_condition U θ

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

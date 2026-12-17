import Proofs.dynamical_system_quotients

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} {n : ℕ}

def structure_with_polynomial_data.matrix_patch (U : structure_with_polynomial_data X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • ψ + (v.2.2 : ℝ) • κ

variable [TopologicalSpace X]

def structure_with_polynomial_data.global_zeta_properties (U : structure_with_polynomial_data X n) (Λ : X → ℝ) (c : ℕ) : Prop := ∀ (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k →
  (∀ i, σ i ∈ U.bounded_function_subalgebra ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.monodromy_around_circle f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + c * U.α x)) ∧ max_abs_value σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

structure dynamical_system_data.one_dim_setup (A : dynamical_system_data X) (U : structure_with_polynomial_data X n) (ψ κ θ : X → ℝ) (m : ℕ) : Prop where
  prime_homogeneous_ideal_from_evaluation : U.connected_branch_chart
  pos : 0 < m
  bound : A.height_bounded_by U ψ
  order_triviality : A.constant_pullback U
  over_set_definition : A.order_growth_condition U θ
  free : ∃ c : ℕ, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (κ + (c : ℝ) • U.α) ∧ U.admissible_data_condition_linear_recurrence_and_polynomial_bounds ((m : ℝ) • ψ + (c : ℝ) • U.α)
  boundary : U.is_difference_of_basis_elements θ ∧ U.Le 0 θ
  finite : ∀ ε > (0 : ℝ), U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤
  norm_bound_term : ∀ v, A.sublevel_set_inclusion U κ (U.matrix_patch ((m : ℝ) • ψ) κ v)
  exact : ∃ c : ℕ, ∀ v, U.global_zeta_properties (U.matrix_patch ((m : ℝ) • ψ) κ v) c

def main_theorem_statement_height_bound_conjectures_3_2 : Prop := ∀ (n m : ℕ) (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (U : structure_with_polynomial_data X (n + 1))
  (ψ κ θ : X → ℝ), A.one_dim_setup U ψ κ θ m → ∀ ε > (0 : ℝ), U.algebraic_independence_bounding (κ - ψ + ε • U.α)

end bounded_height_framework.height_bound_conjectures_2

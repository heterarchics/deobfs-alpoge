import Proofs.weight_function_modular_axioms

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

def dimension_inequality_property : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (φ B : X → ℝ), U.connected_branch_chart →
  U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → 2 * dim (U.submatrix_adjugate_row φ) ≤ dim (U.submatrix_adjugate_row (φ + B)) + dim (U.submatrix_adjugate_row (φ - B))

def structure_with_polynomial_data.submodule_2 {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (a : lifting_data_valuation_ring_axioms (n + 1)) (x : X) : ℂ :=
  U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)

def weierstrass_division_property : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (a : lifting_data_valuation_ring_axioms (n + 1))
  (f : X → ℂ), U.valid_branch_chart → U.monodromy_around_circle f → ((∀ x ∈ U.Ω, U.submodule_2 a x * f x = 0) → ∀ x ∈ U.Ω, f x = 0) ∧
  ((∀ x ∈ (U.slice a).Ω, f x = 0) → ∃ g, U.monodromy_around_circle g ∧ ∀ x ∈ U.Ω, f x = U.submodule_2 a x * g x) ∧
  ((U.slice a).Δ ≠ 0 → (∀ u : ℕ, ∃ g, U.monodromy_around_circle g ∧ ∀ x ∈ U.Ω, f x = U.submodule_2 a x ^ u * g x) → ∀ x ∈ U.Ω, f x = 0)

def torsion_point_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (B : X → ℝ), U.valid_branch_chart →
  U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → ∀ᶠ L in integer_real_part_set n, ∀ m : ℕ, 1 ≤ m →
    (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.submatrix_adjugate_row (B + (k : ℝ) • U.α)) : ℤ)) m =
      dim ((U.line_chart L).submatrix_adjugate_row (B + (m : ℝ) • (U.line_chart L).α))

def exponential_integrability_preservation : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (φ : X → ℝ), U.valid_branch_chart →
  ContinuousOn φ U.Ω → U.top_val (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ → ∀ᶠ L in integer_real_part_set n,
    (U.line_chart L).top_val (fun x => ENNReal.ofReal (Real.exp (φ x + n * (U.line_chart L).α x))) < ⊤

def linear_dimension_growth : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (B : X → ℝ) (m : ℕ), C.valid_branch_chart →
  C.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → 1 ≤ m → (dim (C.submatrix_adjugate_row (B + (m : ℝ) • C.α)) : ℝ) = m * C.degree_2 + C.frame_degree B + C.genus_2

def recursive_height_bound_chain : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (κ θ : X → ℝ) (ε : ℝ), C.valid_branch_chart →
  C.is_difference_of_basis_elements κ → C.is_difference_of_basis_elements θ → C.Le 0 θ → 0 ≤ ε →
  C.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤ → C.frame_degree κ - (1 + ε) * C.frame_degree θ ≤ 2 * C.genus_2

def telescoping_theta_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart → ∃ c : ℕ,
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.bounded_function_subalgebra ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.fiber_of_p (U.p x₀), x ≠ x₀ → f x = 0

structure full_structural_bundle_height_bound_conjectures_3 : Prop where
  cond_implication_prop : dimension_inequality_property
  cond_implication_b : weierstrass_division_property
  cond_implication_2 : torsion_point_condition
  cond_implication_g_2 : exponential_integrability_preservation
  linear_dim_growth : linear_dimension_growth
  adjunction : recursive_height_bound_chain
  separation : telescoping_theta_bound

end bounded_height_framework.height_bound_conjectures_2

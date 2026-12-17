import Proofs.analytic_curve_integral_closure

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {X : Type} {n g : ℕ}

def log_weighted_sum (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) : ℝ :=
  Real.log (max_abs_value (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x)

structure good_covering_structure [TopologicalSpace X] (U : structure_with_polynomial_data X n) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (G : Finset ℕ) (ψ : X → ℝ) :
    Prop where
  pos : 0 < g
  fibre : ∀ x, (C x).good_hypotheses ∧ (C x).global_zeta_properties ∧ (C x).sub_equiv_mapped_inductive ∧ (C x).cardinality_delta_norm_bounds = G ∧ IsIntegrallyClosed (C x).ring
  weakly_differentiable_of_norm_bounded : ∀ j w, U.polynomial_growth_holomorphic fun x => (C x).c j w
  chain_from_atTop_convergence : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ
  model : ∀ σ, U.power_series_interpolation_condition σ → ∃ N e C', full_reduction_structure_axioms (C ∘ σ) N e C' ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (-e / N)

def covering_pair_condition_integral_covering_and_lifting (U : structure_with_polynomial_data X n) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) : Prop :=
  0 < W ∧ (∀ p ∈ P, p.2 ∣ W) ∧ ∀ x ∈ U.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0

def main_approximation_statement_integral_covering_and_lifting : Prop := ∀ (n g W : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g)
  (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ)), U.connected_branch_chart → good_covering_structure U C G ψ → covering_pair_condition_integral_covering_and_lifting U C P W →
    ∀ ε > (0 : ℝ), U.algebraic_independence_bounding (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - log_weighted_sum C P W + ε • U.α)

def constant_coefficient_on_domain : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X 1) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (G : Finset ℕ)
  (ψ : X → ℝ), U.connected_branch_chart → good_covering_structure U C G ψ → U.Le ψ 0 → ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, C x = C x'

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

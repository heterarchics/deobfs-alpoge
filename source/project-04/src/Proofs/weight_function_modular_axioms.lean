import Proofs.covering_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

def structure_embedding : Prop := ∀ n : ℕ, ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1))
  (a : complex_vector_main_multivariable_approximation (n + 1)) (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ), U.valid_branch_chart → (U.slice a).Δ ≠ 0 →
  (∀ i, U.holomorphic_on_chart (g i)) → 0 ≤ c → 1 ≤ m → ∀ f ∈ (U.slice a).degree_submodule ((U.slice a).integrand g c m),
    ∃ F ∈ U.degree_submodule (U.integrand g c (m + 1)), EqOn F f (U.slice a).Ω ∧
      U.top_val (fun x => ‖F x‖ₑ ^ 2 * U.integrand g c (m + 1) x) ≤
        C * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * (U.slice a).top_val fun x => ‖f x‖ₑ ^ 2 * (U.slice a).integrand g c m x

def bump_function_estimate : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.valid_branch_chart → (∀ i, U.holomorphic_on_chart (g i)) → 0 ≤ c → ∀ x₀ ∈ U.Ω, 0 < le_sq_bound g x₀ →
    ∃ F ∈ U.degree_submodule (U.integrand g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.fiber_of_p (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.top_val (fun x => ‖F x‖ₑ ^ 2 * U.integrand g c (n + 1) x) ≤
        ENNReal.ofReal (C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x₀)) ^ n * le_sq_bound g x₀ ^ (-c))

def degree_growth_condition {d : ℕ} (E : ℕ → covering_space_data (d + 2)) : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
  (U : structure_with_polynomial_data X (n + 1)) (y : X → complex_vector_main_multivariable_approximation (d + 2)) (L : X → ℝ) (c : ℝ), U.connected_branch_chart → U.is_admissible_tuple y → U.is_difference_of_basis_elements L → 0 < c →
  (∃ᶠ j in atTop, c * (E j).deg ≤ dim ((U.pull ((E j).proj y)).cauchy_bounded_distance (L ∘ (E j).proj y))) →
    ∃ᶠ l in random_matrix_product_filter n, (U.line_chart l).quotient_index (teichmuller_product y) ≤ 2 * (U.line_chart l).quotient_index L

def auxiliary_transfer_statement : Prop := ∀ d : ℕ, ∃ E : ℕ → covering_space_data (d + 2), degree_growth_condition E

variable {X : Type} [TopologicalSpace X] {n d : ℕ}

def structure_with_polynomial_data.weighted_sum_of_generators (U : structure_with_polynomial_data X n) (y : X → complex_vector_main_multivariable_approximation d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • teichmuller_product y + (v.2.2 : ℝ) • κ

structure structure_with_polynomial_data.weight_function_structure (U : structure_with_polynomial_data X n) (y : X → complex_vector_main_multivariable_approximation d) (κ : X → ℝ) : Prop where
  free : ∃ c : ℕ, U.vertical_independent (κ + (c : ℝ) • U.α)
  finite : ∀ ε > (0 : ℝ), U.top_val (fun x => ENNReal.ofReal (Real.exp (κ x - ε * root_element y x))) < ⊤
  bounded : ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.degree_d_covering π e → admits_covering_lift y π →
    (U.pull π).adjoin_element_reduction_mod_p (U.weighted_sum_of_generators y κ v ∘ π) ⊆ (U.pull π).cauchy_bounded_distance ((κ + U.weighted_sum_of_generators y κ v) ∘ π)
  exact : ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k → (∀ i, σ i ∈ U.cauchy_bounded_distance ((k : ℝ) • U.weighted_sum_of_generators y κ v)) →
    ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.holomorphic_on_chart f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.weighted_sum_of_generators y κ v x + c * U.α x)) ∧
      le_sq_bound σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

def perturbation_of_weight_function : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (y : X → complex_vector_main_multivariable_approximation (d + 2))
  (κ : X → ℝ) (b : Fin (n + 1) → Fin (d + 2)), U.connected_branch_chart → IsOpen U.Ω → U.is_admissible_tuple y →
    U.Indep (fun i x => y x (b i)) 1 → U.weight_function_structure y κ → ∀ ε > (0 : ℝ), U.algebraic_independence_bounding (κ - teichmuller_product y + ε • U.α)

structure verification_structure_A : Prop where
  complex_hessian_quadratic_form_main_multivariable_approximation : main_multivariable_approximation.second_derivative_axioms
  green : main_multivariable_approximation.circle_average_identities
  complex_analytic_subalgebra_discriminant_fiber_algebra : main_multivariable_approximation.cauchy_integral_torus
  equiv_solution_concepts : main_multivariable_approximation.equiv_two_solution_concepts
  mollified_function_value : main_multivariable_approximation.laplace_transform_lipschitz
  basic : main_multivariable_approximation.bochner_inequality_main_multivariable_approximation_2
  weak : main_multivariable_approximation.bochner_inequality_with_compensation
  weyl_element : main_multivariable_approximation.cauchy_riemann_approximation

structure entropy_admissibility : Prop where
  pole_instance : verification_structure_A
  lintegral_tsum_ite_eq_change_of_vars : covering_basic_properties
  mass : covering_measure_properties
  cover : dual_map_properties
  slice : covering_slice_properties
  line : covering_linear_substitution_properties
  covering_analytic_ext : covering_analytic_extension
  weakly_differentiable_of_norm_bounded : covering_algebraic_closure_properties
  bernstein : covering_local_bound_estimate
  pointwise : weighted_bound_with_powers
  chart_growth_finiteness : chart_growth_and_finiteness
  change : chart_compatibility_under_jacobian
  local_chart_refinement_2 : local_chart_refinement
  exact_transcendence_degree_integrality : coordinate_jacobian_bound
  two_element_finset : one_dim_chart_parametrizable
  one_dim_chart_analytic : one_dim_chart_analytic_properties
  degree : degree_functional_properties
  construct_jacket_instance : vanishing_order_bound_height_bound_conjectures_3

end bounded_height_framework.height_bound_conjectures_2

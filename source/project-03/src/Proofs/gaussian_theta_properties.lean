module
public import Proofs.automorphism_uniform_density
public import Proofs.norm_scaling_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework.ring_localization_derivation

def finite_generation_property_gaussian_theta_transformations (g M : ℕ) : Prop :=
  ∃ s : Finset (mv_polynomial_over_mv g), (generated_subalgebra_closure g M : Set (mv_polynomial_over_mv g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (scaled_matrix_function (g := g) M))) (s : Set (mv_polynomial_over_mv g))

def transcendence_degree_bound_gaussian_theta_transformations_4 (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (generated_subalgebra_closure g M) ≤ Fintype.card (extended_domain_as_option g)

def decomposition_property_gaussian_theta_transformations_3 (g M : ℕ) : Prop :=
  ∀ F ∈ generated_subalgebra_closure g M, ∃ (D : ℕ) (G : ℕ → mv_polynomial_over_mv g),
    (∀ d, G d ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def integral_dependence_property_gaussian_theta_transformations (g M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → mv_polynomial_over_mv g) (P : mv_polynomial_over_mv g),
    (∀ i, F i ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree k (F i)) → 0 < k → P ∈ generated_subalgebra_closure g M →
    is_polynomial_of_degree (k * T) P → (∃ C : ℝ, ∀ x : invertible_matrix_opens g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial ι ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (Q (m - j)) * P ^ j = 0

def linear_independence_preservation_gaussian_theta_transformations_3 (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → mv_polynomial_over_mv g), (∀ i, F i ∈ generated_subalgebra_closure g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) F → LinearIndependent ℂ F

def all_properties_hold_eventually : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
    finite_generation_property_gaussian_theta_transformations g M ∧ transcendence_degree_bound_gaussian_theta_transformations_4 g M ∧ decomposition_property_gaussian_theta_transformations_3 g M ∧ integral_dependence_property_gaussian_theta_transformations g M ∧
      linear_independence_preservation_gaussian_theta_transformations_3 g M

def all_properties_at_M (g M : ℕ) : Prop :=
  finite_generation_property_gaussian_theta_transformations g M ∧ transcendence_degree_bound_gaussian_theta_transformations_4 g M ∧ decomposition_property_gaussian_theta_transformations_3 g M ∧ integral_dependence_property_gaussian_theta_transformations g M ∧
    linear_independence_preservation_gaussian_theta_transformations_3 g M

end bounded_height_framework.gaussian_theta_transformations

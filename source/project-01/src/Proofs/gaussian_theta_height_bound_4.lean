module
public import Proofs.gaussian_theta_height_bound_2
public import Proofs.abelian_height_morphism
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

def height_bound_conjecture_gaussian_theta_transformations_4 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ N N₁ : ℕ, 0 < N ∧ field_extension_degree_bound_gaussian_theta_transformations g M hM N₁ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → periodicity_and_measure_condition hM ρ y N₁ →
        ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∃ a : L, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 L),
            ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
              Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.global_height_at_place w

def conditional_result_a : Prop :=
  height_bound_conjecture_gaussian_theta_transformations_4 → base_change_lift_of_conditions → morphism_lifting_property → local_factor_scaling →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM) →
    nonvanishing_gradient_proposition_gaussian_theta_transformations_2

def conditional_result_b : Prop :=
  height_bound_conjecture_gaussian_theta_transformations_4 → base_change_lift_of_conditions → morphism_lifting_property → local_factor_scaling →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM) →
    eventually_nonneg_height_with_primitive_root

end bounded_height_framework_2.gaussian_theta_transformations

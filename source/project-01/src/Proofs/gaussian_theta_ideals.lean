module
public import Proofs.theta_function_analyticity
public import Proofs.shifted_box_lattice_injectivity
public import Proofs.gaussian_theta_transformations_9

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial NumberField MeasureTheory

def algebraic_independence_property_gaussian_theta_transformations (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
        ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
          (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ), symmetric_positive_definite_complex_matrix τ' →
          (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
          ∀ (n : ℕ) (r : Fin n → intermediate_field_from_ratio hM ρ) (c : Fin n → ℂ), c ≠ 0 →
            (∀ᵐ z, ∑ j, c j * twisted_rational_eval s τ' σ ε ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z = 0) →
              ∃ e : Fin n → intermediate_field_from_ratio hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
                ∑ j, e j * r j = 0

def algebraic_element_in_base_field_gaussian_theta_transformations_2 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → ideal_base_change_property L i τ M →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ k : intermediate_field_from_ratio hM ρ, IsAlgebraic L k →
          k ∈ Set.range (algebraMap L (intermediate_field_from_ratio hM ρ))

def main_implication_conjecture_gaussian_theta_transformations_3 : Prop :=
  extended_ideal_properties → zero_set_of_analytic_nonzero_fn_is_null →
    ∀ (g M : ℕ) (hM : 0 < M), algebraic_independence_property_gaussian_theta_transformations g M hM → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM →
      range_membership_from_ae_constancy g M hM

def ideal_containment_property_gaussian_theta_transformations (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M ≤
          Ideal.map (MvPolynomial.map i) (extended_vanishing_ideal L i τ M)

def ideal_containment_for_large_multiples_gaussian_theta_transformations_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ideal_containment_property_gaussian_theta_transformations g M

def homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3 : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → symmetric_positive_definite_complex_matrix τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (derivation_rank_kernel_structure g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (theta_function_gaussian_theta_transformations_3 N τ z) G}) ≤ (k * N ^ 2) ^ g

def prime_ideal_condition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ), symmetric_positive_definite_complex_matrix τ →
      (evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ M σ ε).IsPrime

def implies_prime_ideal : Prop :=
  extended_ideal_properties → prime_ideal_condition

def transcendence_degree_exact : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ), 1 ≤ g → 2 ≤ M → 2 ∣ M → symmetric_positive_definite_complex_matrix τ → (∀ c, ε c ≠ 0) →
      (∃ v : Fin (g + 1) →
          MvPolynomial (derivation_rank_kernel_structure g M) ℂ ⧸ evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ M σ ε,
        AlgebraicIndependent ℂ v) ∧
      ∀ v : Fin (g + 2) →
          MvPolynomial (derivation_rank_kernel_structure g M) ℂ ⧸ evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ M σ ε,
        ¬ AlgebraicIndependent ℂ v

def chain_to_transcendence_degree_gaussian_theta_transformations_2 : Prop :=
  extended_ideal_properties → theta_quasi_periodicity_gaussian_theta_transformations_3 → theta_derivative_linear_independence_gaussian_theta_transformations → homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3 →
    transcendence_degree_exact

def prime_ideal_preserved_under_embedding_gaussian_theta_transformations_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    (P : Ideal (MvPolynomial ι L)) (i s : L →+* ℂ),
      (Ideal.map (MvPolynomial.map i) P).IsPrime → (Ideal.map (MvPolynomial.map s) P).IsPrime

def prime_ideal_equality_from_independence_gaussian_theta_transformations_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P Q : Ideal (MvPolynomial ι ℂ)) (n : ℕ), P.IsPrime → Q.IsPrime →
    P ≤ Q → (∃ v : Fin n → MvPolynomial ι ℂ ⧸ Q, AlgebraicIndependent ℂ v) →
    (∀ v : Fin (n + 1) → MvPolynomial ι ℂ ⧸ P, ¬ AlgebraicIndependent ℂ v) → P = Q

def prime_implies_gaussian_theta_transformations : Prop :=
  prime_ideal_condition → ∀ (g M : ℕ) (hM : 0 < M), algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM

def main_theorem_gaussian_theta_transformations_8 : Prop :=
  extended_ideal_properties → zero_set_of_analytic_nonzero_fn_is_null → prime_ideal_condition → transcendence_degree_exact →
    prime_ideal_preserved_under_embedding_gaussian_theta_transformations_2 → prime_ideal_equality_from_independence_gaussian_theta_transformations_2 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      algebraic_independence_property_gaussian_theta_transformations g M hM

def g_zero : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), algebraic_independence_property_gaussian_theta_transformations 0 M hM

def uniform_bound_implies_gaussian_theta_transformations : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → algebraic_independence_property_gaussian_theta_transformations g M hM) →
    ideal_containment_for_large_multiples_gaussian_theta_transformations_3 → algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2

end bounded_height_framework_2.gaussian_theta_transformations

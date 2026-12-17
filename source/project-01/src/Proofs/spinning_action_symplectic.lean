module
public import Proofs.theta_constants_ring

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial

def equivalence_of_hermmitian_forms (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' → theta_proportional_gaussian_theta_transformations_2 M τ τ' →
    ∃ γ, level_M_symplectic_condition M γ ∧ τ' = numerator_block γ τ

def spinning_fixed_implies_identity_or_negation (g M : ℕ) : Prop :=
  ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    level_M_symplectic_condition M γ → symmetric_positive_definite_complex_matrix τ → numerator_block γ τ = τ → γ = 1 ∨ γ = -1

def smooth_localization_condition (g M : ℕ) [NeZero M] : Prop :=
  (∃ s, mod2_compatibility s ∧ theta_product_polynomial (g := g) M s ∉ theta_ideal g M) ∧
    ∀ s, mod2_compatibility s →
      Algebra.Smooth ℂ
        (Localization.Away (Ideal.Quotient.mk (theta_ideal g M) (theta_product_polynomial M s)))

def uniform_level_divisibility_conjecture : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    equivalence_of_hermmitian_forms g M ∧ spinning_fixed_implies_identity_or_negation g M ∧
      (haveI : NeZero M := ⟨hM.ne'⟩; smooth_localization_condition g M)

def spinning_well_defined_on_symplectic : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → symmetric_positive_definite_complex_matrix τ →
      (denominator_block γ τ).det ≠ 0 ∧ symmetric_positive_definite_complex_matrix (numerator_block γ τ)

def spinning_action_laws : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → symmetric_positive_definite_complex_matrix τ →
      numerator_block (γ * δ) τ = numerator_block γ (numerator_block δ τ) ∧
        numerator_block (-γ) τ = numerator_block γ τ

def spinning_fixed_point_torsion : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → symmetric_positive_definite_complex_matrix τ → numerator_block γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def finite_order_implies_identity_n3 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → congruent_identity_mod_n n γ → γ = 1

def spinning_order3_trace_condition (g M : ℕ) : Prop :=
  ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, level_M_symplectic_condition M γ →
    congruent_identity_mod_n 3 γ ∨ congruent_identity_mod_n 3 (-γ)

def differentiability_of_theta_series : Prop :=
  ∀ (g M : ℕ) (c : derivation_rank_kernel_structure g M) (τ Δ : Matrix (Fin g) (Fin g) ℂ), Δ.IsSymm →
    DifferentiableOn ℂ (fun t : ℂ => theta_series_zero_linear_term M (τ + t • Δ) c) {t | symmetric_positive_definite_complex_matrix (τ + t • Δ)}

def ideal_is_prime_gaussian_theta_transformations_3 : Prop :=
  ∀ g M : ℕ, (theta_ideal g M).IsPrime

def differentiability_implies_prime_ideal : Prop :=
  differentiability_of_theta_series → ideal_is_prime_gaussian_theta_transformations_3

def etale_single_generator_criterion_gaussian_theta_transformations_2 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (w : B) (u : A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) → IsUnit u →
      algebraMap A B u = w ^ k → Algebra.adjoin A {w} = ⊤ → Algebra.Etale A B

def etale_multiple_generator_criterion : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (ι : Type) [Finite ι] (w : ι → B) (u : ι → A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) →
      (∀ i, algebraMap A B (u i) = w i ^ k) → Ideal.span (Set.range u) = ⊤ →
      (∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i) →
      Algebra.adjoin A (Set.range w) = ⊤ → Algebra.Etale A B

def single_implies_multi_etale : Prop :=
  etale_single_generator_criterion_gaussian_theta_transformations_2 → etale_multiple_generator_criterion

end bounded_height_framework_2.gaussian_theta_transformations


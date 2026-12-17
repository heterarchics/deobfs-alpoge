import Proofs.diophantine_approximation_5

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework MvPolynomial

def spectral_gap_data {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R
def polynomial_data_structure (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ spectral_gap_data R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def span_membership_set (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure presentation_data_descent_data_frobenius_lifting (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ automorphic_transfer_framework.affine_set D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → automorphic_transfer_framework.period_domain_seminorm_axiom_bundle D μ₀ → ℂ),
    (∀ i, rational_bounded_by R (χ i) ∧ automorphic_transfer_framework.modular_form_structure D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, automorphic_transfer_framework.matrix_factorization_of_submodule D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ span_membership_set θ (automorphic_transfer_framework.affine_set D μ₀)
  sep : ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀, ∀ μ' ∈ automorphic_transfer_framework.affine_set D μ₀, span_membership_set θ {μ} = span_membership_set θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, theta_series_lie_algebra.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ automorphic_transfer_framework.affine_set D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ span_membership_set θ {μ}, eval x P = 0}
  eqn : ∃ ζ, polynomial_data_structure R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, spectral_gap_data R P) ∧ span_membership_set θ (automorphic_transfer_framework.affine_set D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def polynomially_definable_set (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, polynomial_data_structure b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, spectral_gap_data b P) ∧
    S = {μ ∈ automorphic_transfer_framework.affine_set D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ span_membership_set θ {μ}, aeval (fun o => o.elim η x) P = 0}

def subgroup_congruence_condition (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | rational_bounded_by ω x} →
    polynomially_definable_set D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ automorphic_transfer_framework.h_omega_set D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def finite_classification_bound (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ → ∀ V b, theta_series_lie_algebra.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) V →
  polynomially_definable_set D μ₀ θ b V → {W | good_pair_relation D μ₀ Γ V W}.Finite ∧ {W | good_pair_relation D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, good_pair_relation D μ₀ Γ V W → polynomially_definable_set D μ₀ θ (c b) W

def entropy_bound_function (s : ℕ) : ℕ := ack 26 (s + 1)

def measure_minkowski_constructions : Prop := ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ automorphic_transfer_framework.special_mu_set D → choice_admissibility D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), witt_eval2_map_commute D μ₀ Λ (entropy_bound_function s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ presentation_data_descent_data_frobenius_lifting D μ₀ Λ θ (entropy_bound_function s) ∧
      subgroup_congruence_condition D μ₀ Λ θ (fun ω => entropy_bound_function (ω + s)) ∧ finite_classification_bound D μ₀ Λ θ fun b => entropy_bound_function (b + s)

end diophantine_approximation_bounds_7.Q

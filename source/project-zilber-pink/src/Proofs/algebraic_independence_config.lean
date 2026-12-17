import Proofs.fast_growing_bounds_algebraic_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic MvPolynomial

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ)

def polynomially_definable_set (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ spectral_gap_data b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, spectral_gap_data b P) ∧
      S = {J ∈ affine_set L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ span_membership_set L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

def subgroup_congruence_condition (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), tag_of L J₀ M ≤ Γ → Γ ≤ tag_of L J₀ 1 → ∀ S, (∀ ω : ℕ, lattice_invariant_set L J₀ Γ ω S → polynomially_definable_set L J₀ θ (c ω) S) ∧
    ∀ V W, is_maximal_irreducible_in L J₀ Γ V W → IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ W ⊆ S} S → supported_on_finset L J₀ Γ W (V ∩ S)

def existence_of_theta_zeta_configuration : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ), ∃ ζ, presentation_data_descent_data_frobenius_lifting L J₀ θ M (entropy_bound_function s) ζ ∧
  height_bounded_by L J₀ θ M ζ (saturation_set n (entropy_bound_function (entropy_bound_function s))) (entropy_bound_function (entropy_bound_function s)) ∧ subgroup_congruence_condition L J₀ θ M fun ω => entropy_bound_function (ω + s)

end fast_growing_bounds_algebraic

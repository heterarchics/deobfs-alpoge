import Proofs.algebraic_independence_config

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic MvPolynomial

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ)

def finite_classification_bound (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), tag_of L J₀ M ≤ Γ → Γ ≤ tag_of L J₀ 1 → ∀ V, ring_like_structure_on_relation L J₀ Γ V → ∀ b, polynomially_definable_set L J₀ θ b V →
    {W | is_maximal_irreducible_in L J₀ Γ V W}.Finite ∧ {W | is_maximal_irreducible_in L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, is_maximal_irreducible_in L J₀ Γ V W → polynomially_definable_set L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ span_membership_set L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ spectral_gap_data (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def measure_minkowski_constructions : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ), ∃ ζ, presentation_data_descent_data_frobenius_lifting L J₀ θ M (entropy_bound_function s) ζ ∧
  height_bounded_by L J₀ θ M ζ (saturation_set n (entropy_bound_function (entropy_bound_function s))) (entropy_bound_function (entropy_bound_function s)) ∧ subgroup_congruence_condition L J₀ θ M (fun ω => entropy_bound_function (ω + s)) ∧
    finite_classification_bound L J₀ θ M fun b => entropy_bound_function^[12] (b + s)

end fast_growing_bounds_algebraic

import Proofs.zeta_separation_property

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic MvPolynomial

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def bounded_degree_with_algebraic_independence (c : ℕ → ℕ) : Prop :=
  ∀ V, ring_like_structure_on_relation L J₀ Γ V → ∀ b, polynomially_definable_set L J₀ θ b V →
    {W | is_maximal_irreducible_in L J₀ Γ V W}.Finite ∧ {W | is_maximal_irreducible_in L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, is_maximal_irreducible_in L J₀ Γ V W → polynomially_definable_set L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ span_membership_set L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ spectral_gap_data (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def main_hypothesis_statement_fast_growing_bounds_algebraic : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∀ Γ, witt_eval2_map_commute L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ), ∃ ζ,
  zeta_separation_structure L J₀ θ (Γ ⊓ tag_of L J₀ M) (entropy_bound_function s) ζ ∧ field_degree_height_bound L J₀ θ Γ ζ (saturation_set n (entropy_bound_function (entropy_bound_function s))) (entropy_bound_function (entropy_bound_function s)) ∧
    least_set_intersection_property_fast_growing_bounds_algebraic L J₀ θ M (fun ω => entropy_bound_function (ω + entropy_bound_function s)) ∧ bounded_degree_with_algebraic_independence L J₀ θ Γ fun b => entropy_bound_function^[12] (b + s)

end fast_growing_bounds_algebraic

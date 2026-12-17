import Proofs.diophantine_approximation_property

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic MvPolynomial

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

structure zeta_separation_structure (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, modular_form_structure L J₀ Γ k (θ i)) ∧
    ∀ j f, modular_form_structure L J₀ Γ (k * j) f → ∀ x ∈ span_membership_set L J₀ θ (affine_set L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, matrix_factorization_of_submodule L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ span_membership_set L J₀ θ (affine_set L J₀)
  sep : ∀ J ∈ affine_set L J₀, ∀ J' ∈ affine_set L J₀, span_membership_set L J₀ θ {J} = span_membership_set L J₀ θ {J'} → ∃ γ ∈ Γ, J' = multiplicative_action_instance γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ spectral_gap_data R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, spectral_gap_data R P) ∧ span_membership_set L J₀ θ (affine_set L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def field_degree_height_bound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, ring_like_structure_on_relation L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), graded_finite_generation D K ∧ ζ ∈ K ∧ polynomially_defined_subset L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → graded_finite_generation D K → ζ ∈ K → polynomially_defined_subset L J₀ θ K δ V →
      bounded_separated_set_def L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def main_zeta_property : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∀ Γ, witt_eval2_map_commute L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ), ∃ ζ,
  zeta_separation_structure L J₀ θ (Γ ⊓ tag_of L J₀ M) (entropy_bound_function s) ζ ∧ field_degree_height_bound L J₀ θ Γ ζ (saturation_set n (entropy_bound_function (entropy_bound_function s))) (entropy_bound_function (entropy_bound_function s)) ∧
    least_set_intersection_property_fast_growing_bounds_algebraic L J₀ θ M fun ω => entropy_bound_function (ω + entropy_bound_function s)

end fast_growing_bounds_algebraic

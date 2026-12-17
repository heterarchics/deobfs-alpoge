import Proofs.algebraic_independence_config

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ)

structure group_action_separation_structure (Γ : Subgroup (GL (Fin n) ℤ)) {r' : ℕ} (Θ : Fin r' → period_domain_seminorm_axiom_bundle L J₀ → ℂ) (K : Set ℂ) (s : ℕ) : Prop where
  form : ∃ k ≤ s, ∀ i, modular_form_structure L J₀ Γ k (Θ i)
  sep : ∀ J ∈ affine_set L J₀, ∀ J' ∈ affine_set L J₀, span_membership_set L J₀ Θ {J} = span_membership_set L J₀ Θ {J'} → ∃ γ ∈ Γ, J' = multiplicative_action_instance γ J
  rat : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ J ∈ affine_set L J₀, ∃ J' ∈ affine_set L J₀,
    (σ ∘ ·) '' span_membership_set L J₀ θ {J} = span_membership_set L J₀ θ {J'} ∧ (σ ∘ ·) '' span_membership_set L J₀ Θ {J} = span_membership_set L J₀ Θ {J'}

def j_invariant_height_bound_weierstrass_period_bounds (M s : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ, witt_eval2_map_commute L J₀ Γ s → ∀ V, ring_like_structure_on_relation L J₀ Γ V → ∀ (r' : ℕ) (Θ : Fin r' → period_domain_seminorm_axiom_bundle L J₀ → ℂ) (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
    0 < e → graded_finite_generation D K → ζ ∈ K → group_action_separation_structure L J₀ θ (Γ ⊓ tag_of L J₀ M) Θ K s → polynomially_defined_subset L J₀ Θ K δ V →
      bounded_separated_set_def L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def least_set_intersection_property_fast_growing_bounds_algebraic (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ, galois_scheme_definitions L J₀ Γ → ∀ S, let Z := {J | ∃ γ ∈ tag_of L J₀ M, ∃ J' ∈ S, J = multiplicative_action_instance γ J'}
    (∀ ω : ℕ, lattice_invariant_set L J₀ Γ ω S → polynomially_definable_set L J₀ θ (c ω) Z) ∧
      ∀ V W, is_maximal_irreducible_in L J₀ Γ V W → IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ W ⊆ S} S → supported_on_finset L J₀ Γ W (V ∩ Z)

def iterative_sequence_structure : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ) ζ, presentation_data_descent_data_frobenius_lifting L J₀ θ M s ζ →
  j_invariant_height_bound_weierstrass_period_bounds L J₀ θ M s ζ (saturation_set n (entropy_bound_function s)) (entropy_bound_function s) ∧ least_set_intersection_property_fast_growing_bounds_algebraic L J₀ θ M fun ω => entropy_bound_function (ω + s)

def locally_factorable : Prop := holds_free_lattice_evaluation fun L J₀ M s => ∀ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ) ζ, presentation_data_descent_data_frobenius_lifting L J₀ θ M s ζ →
  ∀ Γ, galois_scheme_definitions L J₀ Γ → ∀ V, ring_like_structure_on_relation L J₀ Γ V → ∃ (s' r' : ℕ) (Θ : Fin r' → period_domain_seminorm_axiom_bundle L J₀ → ℂ) (δ D : ℕ) (K : IntermediateField ℚ ℂ),
    graded_finite_generation D K ∧ ζ ∈ K ∧ group_action_separation_structure L J₀ θ (Γ ⊓ tag_of L J₀ M) Θ K s' ∧ polynomially_defined_subset L J₀ Θ K δ V

end fast_growing_bounds_algebraic

import Proofs.bounded_degree_vanishing

set_option autoImplicit false
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds

def bounded_finiteness_of_irreducible_components (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (eval_family_on_support Γ) V → ∀ δ, bounded_degree_cut Set.univ M δ V →
    {W | is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W}.Finite ∧ {W | is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W → sparse_generator_exists Set.univ M (dim (eval_family_on_support Γ) W) (C δ) W

def uniform_bounded_finiteness : Prop := ∀ g M, 0 < M → tag_of g ∣ M → bounded_finiteness_of_irreducible_components g M fun δ => ack 8 (δ + M)

end approximation_growth_bounds

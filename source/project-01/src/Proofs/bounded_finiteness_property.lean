import Proofs.bounded_degree_vanishing

set_option autoImplicit false
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds

def bounded_finiteness_property_approximation_growth_bounds (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (triple_from_pair Γ) V → ∀ δ, coeff_bounded_radical_ideal Set.univ M δ V →
    {W | is_maximal_irreducible_in (triple_from_pair Γ) Γ V W}.Finite ∧ {W | is_maximal_irreducible_in (triple_from_pair Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, is_maximal_irreducible_in (triple_from_pair Γ) Γ V W → sparse_generator_exists Set.univ M (dim (triple_from_pair Γ) W) (C δ) W

def uniform_bounded_finiteness : Prop := ∀ g M, 0 < M → tag_of g ∣ M → bounded_finiteness_property_approximation_growth_bounds g M fun δ => ack 8 (δ + M)

end approximation_growth_bounds

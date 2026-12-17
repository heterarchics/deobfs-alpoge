import Proofs.bounded_degree_vanishing

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.X
open matrix_quadratic_form_bounds
variable {g : ℕ}

def finite_cover_condition (Γ : Subgroup (multiplicative_submultiplicative g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (S V : Set (triplet_structure g)) : Prop :=
  ∃ 𝒬 : Set (Set (triplet_structure g)), 𝒬.Finite ∧ (𝒬.ncard : ℝ) ≤ ω ∧
    (∀ Q ∈ 𝒬, defect_condition (eval_family_on_support Γ) Γ S V Q ∧ sparse_generator_exists K M (dim (eval_family_on_support Γ) Q) ω Q ∧
      ∃ T, IsLeast {T | schneider_transcendence_height Γ T ∧ Q ⊆ T} T ∧ lattice_invariant_set Γ ω' T) ∧
    ∀ W, defect_condition (eval_family_on_support Γ) Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def uniform_bound_property_rank_dimension_growth (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) → ∀ S V, schneider_transcendence_height Γ S → ring_like_structure_on_relation (eval_family_on_support Γ) V → V ⊆ S →
    ∀ δ D e K, 0 < e → graded_finite_generation D K → bounded_degree_cut K M δ V →
      finite_cover_condition Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) S V

def main_theorem_statement_rank_dimension_growth : Prop := ∀ g M, 0 < M → tag_of g ∣ M → uniform_bound_property_rank_dimension_growth g M (saturation_set g M) (entropy_bound_function M)

end approximation_growth_bounds.X

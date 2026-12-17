import Proofs.bounded_degree_vanishing

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.X
open matrix_quadratic_form_bounds

def subgroup_witness_condition : Prop := ∀ g M, 0 < M → tag_of g ∣ M → ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) →
  ∀ V, ring_like_structure_on_relation (eval_family_on_support Γ) V → ∀ δ D K, graded_finite_generation D K → bounded_degree_cut K M δ V → ∀ W, is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W →
    bounded_degree_cut Set.univ M (iterated_power_tower_bounded_height_finiteness 12 (saturation_set g M δ 1 * D + M ^ (2 * g) + M + 65536)) W

end approximation_growth_bounds.X

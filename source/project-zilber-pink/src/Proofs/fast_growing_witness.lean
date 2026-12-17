import Proofs.bounded_degree_hypothesis

set_option autoImplicit false
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic

def prop_fast_growing_bounds_algebraic : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∀ Γ, witt_eval2_map_commute L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ) ζ,
  zeta_separation_structure L J₀ θ (Γ ⊓ tag_of L J₀ M) s ζ → ∃ ξ, zeta_separation_structure L J₀ θ (Γ ⊓ tag_of L J₀ M) (entropy_bound_function s) ξ ∧
    field_degree_height_bound L J₀ θ Γ ξ (saturation_set n (entropy_bound_function (entropy_bound_function s))) (entropy_bound_function (entropy_bound_function s)) ∧ least_set_intersection_property_fast_growing_bounds_algebraic L J₀ θ M (fun ω => entropy_bound_function (ω + entropy_bound_function s)) ∧
      bounded_degree_with_algebraic_independence L J₀ θ Γ fun b => entropy_bound_function^[12] (b + s)

end fast_growing_bounds_algebraic

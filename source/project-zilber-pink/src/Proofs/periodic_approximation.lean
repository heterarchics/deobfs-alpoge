import Proofs.theta_bound_finite_set

set_option autoImplicit false
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic

def periodic_approximation_property : Prop := holds_free_lattice_evaluation fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ) ζ, presentation_data_descent_data_frobenius_lifting L J₀ θ M s ζ →
  height_bounded_by L J₀ θ M ζ (saturation_set n (entropy_bound_function s)) (entropy_bound_function s) ∧ subgroup_congruence_condition L J₀ θ M (fun ω => entropy_bound_function (ω + s)) ∧ finite_classification_bound L J₀ θ M fun b => entropy_bound_function^[12] (b + s)

end fast_growing_bounds_algebraic

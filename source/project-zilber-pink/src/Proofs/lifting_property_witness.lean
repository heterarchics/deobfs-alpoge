import Proofs.denominator_clearing_lifting
import Proofs.automorphic_form_orbit

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.G
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2

theorem co_exp_ad_eq_xi : period_axiom := fun n L J _ J' m M R r θ' ζ k a b => by
  have h := orbit_set_invariance L m
  obtain ⟨θ, p, q⟩ : ∃ θ, good_condition_for_theta L (affine_set L J) (good_dim L J) (tag_of L J) θ M R ζ ∧
      orbit_set_of_theta L (affine_set L J) (good_dim L J) θ = orbit_set_of_theta L (affine_set L J') (good_dim L J') θ' := by
    rw [← h, ← dimension_invariance_orbit L m, ← indep_J_ackermann_dominated_approximation_5 h]
    exact ⟨θ', (iff_good_condition L).1 a, rfl⟩
  refine ⟨θ, (iff_good_condition L).2 p, ?_⟩
  unfold bounded_integral_condition_fast_growing_bounds_algebraic_3 Over rational_cast_linear_maps at b ⊢
  rwa [show span_membership_set L J θ = span_membership_set L J' θ' from q, ← h, ← indep_J_ackermann_dominated_approximation_5 h, ← submodule_restricted_set_independent_of_J h]

end fast_growing_bounds_algebraic.G

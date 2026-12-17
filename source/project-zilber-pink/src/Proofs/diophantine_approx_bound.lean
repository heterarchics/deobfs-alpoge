import Proofs.diophantine_approximation_bounds_4
import Proofs.symplectic_reduction
import Proofs.bounded_by_iterate
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open matrix_quadratic_form_bounds
theorem rational_approximation_bound_bounded_integer_lifts_and_rational_submodules : polynomial_set_condition := fun g R₀ hR hg => by
  have := N.positivity_siegel_theta_bound_2 g
  refine ⟨1 / N.truncated_composition_in_kernel g, ?_, by positivity, fun τ h => (N.membership_implies_reduction τ h).imp fun _ => N.valuation_bound_by_inverse⟩
  rw [one_div, inv_inv]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans (approximation_growth_bounds.G.eight_times_le_E1 hR hg)
end theta_series_lie_algebra.derivation_eval_structure

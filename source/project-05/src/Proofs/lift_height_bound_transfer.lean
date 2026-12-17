module
public import Proofs.height_bound_auxiliary
public import Proofs.dual_basis_jacobian_determinant
public import Proofs.height_bound_lift
public import Proofs.log_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open MvPolynomial height_bound_growth_estimates

theorem lift_preserves_implications_height_bound_counting_lift_2 : height_bound_growth_estimates := by
  intro G G' hL intro_hypothesis_2 h_approx_update h_param_13
  refine ⟨fun h_intro_var_18 => ?_, fun h_intro_var_18 => ?_⟩ <;>
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    obtain ⟨b, δ, hδ, hD, det_ratio_eq⟩ := pair_determinant_scaling P T hB.1
    have hq' : ∀ i, q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i) := fun i => by
      rw [← hq i]
      field_simp
    first
      | exact auxiliary_height_bound_for_lift hL intro_hypothesis_2 h_approx_update h_param_13 h_intro_var_18 g (pair_with_basis P b) T m k N _ p _ hD
          (transfer_predicate_across_bases_height_bound_growth_estimates_2 det_ratio_eq hB) (transfer_predicate_across_bases_height_bound_growth_estimates_3 det_ratio_eq hF) hq' F y hy
      | exact log_height_bound_or_small_value hL intro_hypothesis_2 h_approx_update h_param_13 h_intro_var_18 g (pair_with_basis P b) T m k N _ p _
          hD
          (transfer_predicate_across_bases_height_bound_growth_estimates_2 det_ratio_eq hB) (transfer_predicate_across_bases_height_bound_growth_estimates_3 det_ratio_eq hF) hq' F y hy

end bounded_height_framework.height_bound_counting_lift

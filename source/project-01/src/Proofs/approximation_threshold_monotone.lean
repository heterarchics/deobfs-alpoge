import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open NumberField bounded_height_framework_2.V.height_bound_roth_theorem

theorem approximation_threshold_monotone_holds : approximation_threshold_monotone_germ_extension_and_height_bounds := by
  intro F _ _ s ι N Λ Λ' x Z hΛ morphism_evaluation_at_points
  exact ⟨fun w a l => (morphism_evaluation_at_points.1 w a l).trans (Real.exp_le_exp.mpr hΛ), morphism_evaluation_at_points.2⟩

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds

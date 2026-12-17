import Proofs.vandermonde_row_invariance
import Proofs.p_adic_approximation_6

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace group_action_laws

theorem group_action_composition_probabilistic_independence_bounds {Γ : Type} (a b : exists_renaming_subgroup) (Z : saturation_set → Γ) : loc_action (a * b) Z = loc_action a (loc_action b Z) := by
  rfl

theorem inverse_action_cancellation {Γ : Type} (a : exists_renaming_subgroup) (Z : saturation_set → Γ) : loc_action a⁻¹ (loc_action a Z) = Z := by
  rw [← group_action_composition_probabilistic_independence_bounds, inv_mul_cancel]
  rfl

end group_action_laws

open group_action_laws in
theorem line_action_compatibility_holds : group_action_laws := by
  intro factorization_eq p _ _ W _ D S U lam m hU hUI h_theta_param R h h' g v j cons_le_sum_pairs hvu hj hg0 hgh h_aeval_eq_13
  have key := factorization_eq instance_of_algebraic_number_theory_minkowski p W D S U lam m hU hUI h_theta_param (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val cons_le_sum_pairs hvu hj hg0 hgh (fun l hl => by rw [group_action_composition_probabilistic_independence_bounds, h_aeval_eq_13 l hl, inverse_action_cancellation])
  rw [← key, smul_smul, mul_inv_cancel_left]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

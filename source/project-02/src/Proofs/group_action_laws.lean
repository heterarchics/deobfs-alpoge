import Proofs.vandermonde_row_invariance
import Proofs.p_adic_approximation_3

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace group_action_laws

theorem rename_mul {Γ : Type} (a b : exists_renaming_subgroup) (Z : product_finite_type → Γ) : loc_rename (a * b) Z = loc_rename a (loc_rename b Z) := by
  rfl

theorem action_inv_cancel {Γ : Type} (a : exists_renaming_subgroup) (Z : product_finite_type → Γ) : loc_rename a⁻¹ (loc_rename a Z) = Z := by
  rw [← rename_mul, inv_mul_cancel]
  rfl

end group_action_laws

open group_action_laws in
theorem line_action_compatibility_holds : group_action_laws := by
  intro factorization_eq p _ _ W _ D S U lam m hU hUI h_theta_param R h h' g v j cons_le_sum_pairs hvu hj hg0 hgh h_aeval_eq_20
  have key := factorization_eq instance_of_algebraic_number_theory_minkowski p W D S U lam m hU hUI h_theta_param (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val cons_le_sum_pairs hvu hj hg0 hgh (fun l hl => by rw [rename_mul, h_aeval_eq_20 l hl, action_inv_cancel])
  rw [← key, smul_smul, mul_inv_cancel_left]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

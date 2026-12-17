module
public import Proofs.subspace_theorem_height
public import Proofs.val_norm_properties
public import Proofs.place_bound_valuation
public import Proofs.place_norm_sum
public import Proofs.log_height_sup_places

@[expose] public section

namespace bounded_height_framework.distance_completeness

theorem field_product_formula_result : main_hypotheses_bundle_main_approximation_theorem := by
  intro F _ _
  exact ⟨fun w x y => ⟨main_hypotheses_bundle_main_approximation_theorem.val_norm_mul w x y, main_hypotheses_bundle_main_approximation_theorem.val_norm_inv w x, main_hypotheses_bundle_main_approximation_theorem.norm_nonneg_schneider_lakserman_estimate w x,
      main_hypotheses_bundle_main_approximation_theorem.val_norm_eq_zero_iff w x, main_hypotheses_bundle_main_approximation_theorem.val_norm_add_le_max w x y⟩,
    fun w N N' => ⟨main_hypotheses_bundle_main_approximation_theorem.bound_ge_one w N, main_hypotheses_bundle_main_approximation_theorem.bound_mul_height_and_place_bounds_2 w N N', main_hypotheses_bundle_main_approximation_theorem.finite_place_value_nonneg w,
      main_hypotheses_bundle_main_approximation_theorem.valuation_le_log_bound w N⟩,
    fun _ hx => ⟨main_hypotheses_bundle_main_approximation_theorem.norm_ne_one_finite hx, main_hypotheses_bundle_main_approximation_theorem.sum_log_norm_zero hx⟩, main_hypotheses_bundle_main_approximation_theorem.sum_log_bound_all_places,
    fun _ _ _ hx => main_hypotheses_bundle_main_approximation_theorem.log_height_as_sum_sup_places hx⟩

end bounded_height_framework.distance_completeness

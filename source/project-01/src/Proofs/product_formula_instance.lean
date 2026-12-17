module
public import Proofs.subspace_theorem_height
public import Proofs.val_norm_properties
public import Proofs.place_bound_valuation
public import Proofs.place_norm_sum
public import Proofs.log_height_sup_places

@[expose] public section

namespace bounded_height_framework_2.distance_completeness

theorem product_formula_axioms_instance_valuation_wronskian_derivation_main : product_formula_axiom := by
  intro F _ _
  exact ⟨fun w x y => ⟨product_formula_axiom.val_norm_mul w x y, product_formula_axiom.val_norm_inv w x, product_formula_axiom.val_norm_nonneg_height_and_place_bounds_2 w x,
      product_formula_axiom.val_norm_eq_zero_iff w x, product_formula_axiom.val_norm_add_le_max w x y⟩,
    fun w N N' => ⟨product_formula_axiom.bound_ge_one w N, product_formula_axiom.bound_mul_height_and_place_bounds_2 w N N', product_formula_axiom.norm_nonneg_number_field_main_result w,
      product_formula_axiom.valuation_le_log_bound w N⟩,
    fun _ hx => ⟨product_formula_axiom.norm_ne_one_finite hx, product_formula_axiom.sum_log_norm_zero hx⟩, product_formula_axiom.sum_log_bound_all_places,
    fun _ _ _ hx => product_formula_axiom.log_height_as_sum_sup_places hx⟩

end bounded_height_framework_2.distance_completeness

module
public import Proofs.height_scaling_laws
public import Proofs.valuation_product_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions

open NumberField

theorem finite_place_log_sup_sum_equals_frank_multiple : finite_place_sup_log_scaling := fun F L _ _ _ _ _ _ _ x hx => by
  simpa only [FinitePlace.coe_apply] using
    bounded_height_framework_2.height_conjectures_and_cross_ratio.valuation_product_formula.product_formula_valuations (K := F) (L := L) x hx

end bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions

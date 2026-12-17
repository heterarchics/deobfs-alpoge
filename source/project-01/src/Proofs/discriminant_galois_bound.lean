import Proofs.specialization_height_bounds_2
import Proofs.intermediate_field_discriminant

theorem ideal_saturation_main_theorems.L.lemma_L : ideal_saturation_main_theorems.C.structure_gauge_data → ideal_saturation_main_theorems.L.discriminant_galois_extension_bound → ideal_saturation_main_theorems.L.finite_intermediate_fields_bound_specialization_height_bounds := fun o _ =>
  ⟨fun s => (1 + s.factorial + 2 + 1) * 4, ((o.closure_under_arithmetic_2 _ _).2 (Computable.succ.comp ((o.closure_under_arithmetic_2 _ _).2 ((o.closure_under_arithmetic_2 _ _).2
    (Computable.const 1) ((o.closure_under_arithmetic_2 _ _).2 Computable.id Computable.id).2.2.2).1 (Computable.const 2)).1)
      (Computable.const 4)).2.1, fun s _ _ _ _ _ _ _ _ p => ideal_saturation_main_theorems.L.main_quantitative_result.from_avg o.hull s p⟩

import Proofs.reduced_arithmetic_resolution
import Proofs.valuation_monotone_lift
import Proofs.bounded_coeff_condition
import Proofs.cone_iterate_computability

namespace bounded_height_framework.height_bound_conjectures_2
open V.algebraic_independence_bounding resolution_approximation_system.divisor_data

theorem bounded_growth_computable_holds : bounded_growth_computable := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[23] G = f (f (f (f^[20] G))) := fun _ _ => rfl
  have h := Cone.cone_iter20_satisfies_property.iterated_99_composition.iterated_99_composition
  rw [bounded_growth_computable, iterated_ackermann_composite_height_bound_conjectures_3, three]
  exact ⟨computability_preservation_result _ (computability_preservation_result _ (computability_preservation_result _ Cone.cone_iter20_computable)),
    lift_preserves_valuation_base_change adelic_structure.main_result_140 bounded_coefficient_condition ⟨h, h.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num)⟩
      (resolution_approximation_system.iterate_pair_distinct _ Cone.cone_iter20_satisfies_property (Cone.cone_iter20_bounded _ fun _ => le_rfl))⟩

theorem uniform_height_bound_exists_height_bound_conjectures_3_3 : uniform_height_bound_exists_height_bound_conjectures_3_2 := (implies_main_conclusions adelic_structure.main_result_140 bounded_growth_computable_holds.2).1

theorem height_bound_exists_proof : height_bound_exists_height_bound_conjectures_3 := (implies_main_conclusions adelic_structure.main_result_140 bounded_growth_computable_holds.2).2

end bounded_height_framework.height_bound_conjectures_2

import Statements.EffectiveFaltingsDefinitions
import Proofs.iterate_height_bound_2
import Proofs.iterate_torsion_galois

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace effective_faltings_proof

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_3.derivation_height_main bounded_height_framework.recursive_bound_theorems.derivation_height_main in
theorem is_shift (a : ℕ → ℕ) : shifted_bound_function_algebraic_independence_bounding a = fun g d => a (g + d) := rfl

theorem T_r_determine_point : EffectiveFaltings.AbelianSetting.OffCosetsWith (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[5] bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance)
      (fun g d => bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[5] bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance (g + d)) ↔
    (type_of% @_root_.abelian_variety_computability.height_bound_statement_for_5th_iterate) := by
  rw [is_shift]
  exact effective_faltings_root_correspondence.off_cosets_with_iff_root _ _

theorem statement_with_specific_sequence : EffectiveFaltings.StatementWith (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[5] bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance) :=
  ⟨(bounded_height_framework.recursive_bound_theorems.derivation_height_main.computable_k_iterate 5).1, T_r_determine_point.mpr _root_.abelian_variety_computability.height_bound_statement_for_5th_iterate,
    fun b => bounded_height_framework.iterate_ackermann_properties.row_at_label 5 b⟩

theorem t_maps_to_aeval : EffectiveFaltings.Statement :=
  ⟨⟨_, statement_with_specific_sequence⟩, effective_faltings_root_correspondence.f_is_additive.mpr _root_.abelian_variety_computability.cone_existence_property_holds⟩

end effective_faltings_proof

end

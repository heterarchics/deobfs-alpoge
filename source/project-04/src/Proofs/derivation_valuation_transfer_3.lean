import Proofs.valuation_submodule_constructions
import Proofs.valuation_automorphism_lift
import Proofs.derivation_valuation_transfer_4
set_option autoImplicit false

namespace transcendence_main_conjectures.integral_element_valuation_separation.C
open derivation_approximation_framework

theorem derivation_valuation_transfer_from_hypotheses (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) : transcendence_main_conjectures.C.derivation_valuation_transfer_valuation_submodule_constructions := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f _ F w kronecker_delta_index
  have reduction_mod_W : ∀ O : ValuationSubring M, derivation_on_ideal_derivation_extension_algebraic k O → (∀ a, algebraMap K M a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap K M)) := fun O d =>
    have _ := d.1
    derivation_approximation_framework.valuation_ring_derivation_automorphism.lower_step_map (algebraMap K M) O
  refine ⟨fun g h O d n ϖ p => ?_, fun ι κ _ b g m m0 index_three _ hg O d j o => ?_⟩
  · have e : w ⌈/⌉ w = 1 := le_antisymm ((ceilDiv_le_iff_le_mul kronecker_delta_index).2 (mul_one w).ge) (Nat.pos_of_ne_zero fun t => kronecker_delta_index.not_ge ((ceilDiv_le_iff_le_mul kronecker_delta_index).1 t.le))
    show cone_small_valuation E O w (_ * ϖ ^ (w - w ⌈/⌉ w)) 1
    rw [e]
    exact ((def_reindex_slice f F lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity d (reduction_mod_W O d) kronecker_delta_index kronecker_delta_index (h _)).1 ϖ p).2 n
  · obtain ⟨a, c⟩ := def_reindex_slice f F lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity d (reduction_mod_W O d) m0 (μ := transcendence_main_conjectures.C.reduction_maps_element_into_image D w b (O.comap (algebraMap K M))) (lt_max_of_lt_left one_pos)
      ((((C_implies_main_result k K f.fg σ z D f).1 _ m).1 _).1 (hg j) _)
    refine ⟨fun ϖ p => ?_, c ι b w kronecker_delta_index index_three (fun r poly_f h => max_le poly_f (Nat.sInf_le ⟨poly_f, h⟩)) o⟩
    show cone_small_valuation E O m (_ * ϖ ^ (m - m ⌈/⌉ 0)) 1
    rw [ceilDiv_zero]
    exact (a ϖ p).1
end transcendence_main_conjectures.integral_element_valuation_separation.C

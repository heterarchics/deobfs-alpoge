import Proofs.transcendence_witness
import Proofs.valuation_field_transfer

set_option autoImplicit false
namespace transcendence_main_conjectures.computable_field_resolution
theorem grw (wd : derivation_frame_existence.primcodable_structure.bounded_coefficient_characterization) (sz : derivation_frame_existence.primcodable_structure.conditions) : transcendence_main_conjectures.valuation_extension_and_approximation := by
  intro L _ _ ι _ y t
  exact ⟨fun _ _ _ s _ _ l e => ⟨val wd s.injective l e, isomorphic_extension_criterion wd s.injective l e, adjoin_algebraic_of_algebraically_independent wd s.injective l e, exists_root_extending_independent_tuple wd s.injective l e⟩, eventually_relation_for_range_generators wd sz⟩
end transcendence_main_conjectures.computable_field_resolution

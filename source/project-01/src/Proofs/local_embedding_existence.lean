import Proofs.definable_valuation_fields
import Proofs.invariant_poly_transcendence

set_option autoImplicit false
namespace derivation_frame_existence

theorem local_embedding_existence_instance : local_embedding_existence_and_classification := fun _ _ G _ _ _ _ _ _ _ _ _ h =>
  have := Fintype.ofFinite G
  ⟨fun t ht => existence_of_A_with_combined_property.implies_loc h.transcendental_x h.fixed t fun φ g e => h.free φ g (e ▸ ht), fun φ ψ _ e => existence_of_A_with_combined_property.trans h.fixed φ ψ e⟩

end derivation_frame_existence

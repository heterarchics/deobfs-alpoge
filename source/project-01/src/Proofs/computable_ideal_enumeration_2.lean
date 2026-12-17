import Proofs.integral_equiv_main_conj
import Proofs.computable_ideal_enumeration
import Proofs.computable_ring_existence

namespace computable_enumeration_number_fields

open NumberField IntermediateField galois_stabilizer_spec matrix_quadratic_forms_2

theorem implies_computable_enumeration_number_fields_3 {L b} (h : computable_integral_element_list L b) : computable_lattice_enumeration L b := by
  intro α _ δ d o
  have e {x} {A : proper_integral_group_scheme ℚ⟮α⟯} : cone_lift_structure x A ↔ matrix_quadratic_forms_2.cone_lift_structure x A.forget_to_base_structure :=
    and_congr_right' (and_congr_right' valuation_ring_char_property)
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨integral_closure_to_algebra A, ring_membership_equiv.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (ring_membership_equiv.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem computable_ideals_existence : computable_list_existence := ⟨matrix_quadratic_forms_2.computable_ideals_existence.1, fun c =>
  (matrix_quadratic_forms_2.computable_ideals_existence.2 c).imp (fun k G b => (k G b).imp fun _ h => ⟨h.1, implies_computable_enumeration_number_fields_3 h.2⟩)
    fun k G => (k G).imp fun _ h => ⟨h.1, fun b => implies_computable_enumeration_number_fields_3 (h.2 b)⟩⟩

end computable_enumeration_number_fields

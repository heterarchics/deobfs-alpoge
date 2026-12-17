import Proofs.bounded_approx_enumeration
import Proofs.structure_transfer_isomorphism
import Proofs.computable_discriminant_bound

namespace computable_enumeration_number_fields

open NumberField IntermediateField galois_stabilizer_spec matrix_quadratic_forms_2

theorem ring_membership_equiv {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {b : ℕ} {δ : 𝓞 K} :
    A.cover_structure b δ ↔ matrix_quadratic_forms_2.cover_structure b (δ : K) A.forget_to_base_structure :=
  and_congr_right' (forall_congr' fun w => ⟨fun h E u => property_transfer_via_forget.1 (h ((extension_norm_one_iff_not_in_ideal E δ).1 u)), fun h u =>
    (axiom_bundle.nonempty_kz_exponential_property w).elim fun E => property_transfer_via_forget.2 (h ⟨E.p, E.e, E.above⟩ ((extension_norm_one_iff_not_in_ideal _ δ).2 u))⟩)

theorem implies_computable_enumeration_number_fields_2 {L b} (h : computable_enumeration_property L b) : computable_list_characterizes_property L b := by
  intro α _ δ d o
  have e {x} {A : proper_integral_group_scheme ℚ⟮α⟯} : cone_lift_structure x A ↔ matrix_quadratic_forms_2.cone_lift_structure x A.forget_to_base_structure :=
    and_congr_right' (and_congr_right' valuation_ring_char_property)
  have c : (((2 * δ : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : algebraic_closure_Q_abelian_variety_classification) = 2 * ((δ : ℚ⟮α⟯) : algebraic_closure_Q_abelian_variety_classification) := rfl
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  rw [← c] at p q
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨integral_closure_to_algebra A, ring_membership_equiv.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (ring_membership_equiv.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem main_conjecture_holds_matrix_quadratic_forms : main_conjecture := fun c => (matrix_quadratic_forms_2.main_conjecture_holds_matrix_quadratic_forms c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, implies_computable_enumeration_number_fields_2 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => implies_computable_enumeration_number_fields_2 (h.2 b)⟩

end computable_enumeration_number_fields

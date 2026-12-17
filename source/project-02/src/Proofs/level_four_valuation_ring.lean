import Proofs.valuation_axiom_hierarchy
import Proofs.valuation_residue_lifting
import Proofs.valuation_subring_existence

namespace bounded_height_framework.filter_structure_shift_lift_convexity

theorem level_four_axiom_implies_valuation_ring_extension (_h : level_five_axiom) : submodule_generation_predicate := by
  intro K L _ _ _ _ _ _ W hW
  have h1 := valuation_ring_lifting_residue.residue_field_alg_closed_valuation_ring_lifting_residue W
  have h2 := valuation_ring_lifting_residue.residue_field_char_zero_valuation_ring_lifting_residue W hW
  refine ⟨h1, h2, fun V => ⟨valuation_ring_lifting_residue.snd_via_image V, valuation_ring_lifting_residue.gen_element_of_index_schanuel_main_existence V, valuation_ring_lifting_residue.integral_iff_transcendental_residue V,
    fun x hx => ⟨valuation_ring_lifting_residue.integral_implies_transcendental_over_K V hx, valuation_ring_lifting_residue.val_ev_dominated_by_const V hx⟩⟩, fun b => ?_, fun Q => valuation_ring_lifting_residue.valuation_subring_properties_quasi Q⟩
  have := valuation_ring_lifting_residue.snd_via_image b.1
  exact valuation_ring_lifting_residue.valuation_subring_properties_alg_closed b

end bounded_height_framework.filter_structure_shift_lift_convexity

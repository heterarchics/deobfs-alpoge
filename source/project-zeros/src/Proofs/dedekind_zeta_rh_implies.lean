import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_characters_lseries
import Proofs.hecke_lseries_number_field

namespace invariant_function_structure

theorem dedekind_zeta_rh_implies_universal_rh_property : dedekind_zeta_rh → universal_rh_like_property := by
  intro h_valuation_elem K _ _ c
  obtain ⟨M, _, _, h⟩ := invariant_function_structure.hecke_characters_and_lseries.exists_number_field_extension_hecke_characters_and_lseries c
  exact invariant_function_structure.hecke_characters_and_lseries.number_field_extension_property_hecke_characters_and_lseries h_valuation_elem h

end invariant_function_structure

import Proofs.scheme_gluing_sections
import Proofs.scheme_immersion_tensor_lift
import Proofs.group_object_dvr_transfer
import Proofs.homogenize_sheaf_section
import Proofs.smooth_group_locus

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField CategoryTheory

theorem main_conjecture_statement_holds_matrix_quadratic_forms_3 : main_conjecture_statement_matrix_quadratic_forms_2 := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (germ_image_set w)) := by
    rw [germ_image_set, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := exists_over_spec_with c (germ_image_set w)
  obtain ⟨d, hd⟩ := h.discrete_valuation_ring_extension law
  obtain ⟨_, k⟩ := h.group_object_from_dvr_structure hd
  exact ⟨Grp.mk G, h.proper, h.mollified_smooth (h.pullback_residue_reduced hπ law), k⟩

end matrix_quadratic_forms_2

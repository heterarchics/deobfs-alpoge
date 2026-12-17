module
public import Proofs.torsion_bound_weierstrass
import Proofs.eisenstein_weierstrass_rho
import Proofs.number_field_torsion_extension
import Proofs.galois_frame_coordinates

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem frame_existence_j_invariant_torsion_2 : frame_existence_j_invariant_torsion_3 := by
  intro F _ _ W p _ _ h
  obtain ⟨hΔ, h_span_insert, -, hN⟩ := h
  obtain ⟨L, _, _, ⟨f⟩⟩ := exists_number_field_extension_j_invariant_torsion W p hΔ
  exact ⟨L, inferInstance, inferInstance,
    f.frame_existence_for_weierstrass_curve ⟨weierstrass_invariant_j_nonzero hΔ h_span_insert, weierstrass_invariant_j_ne_1728 hΔ h_span_insert⟩ hN⟩

end valuation_height_bounds_4.entropy_structure

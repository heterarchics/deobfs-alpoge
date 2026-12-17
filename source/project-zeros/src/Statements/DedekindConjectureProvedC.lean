import Statements.DedekindConjecture
import Proofs.dedekind_zeta_ratios

set_option autoImplicit false

namespace dedekind_quotient

theorem compositum_proved : DedekindConjecture.Quotient := by
  first
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := spectral_character_approximation.dedekind_zeta_identities.dedekind_zeta_ratio_meromorphic_dedekind_zeta_identities k K
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := spectral_character_approximation.dedekind_zeta_identities.dedekind_zeta_ratio_meromorphic_dedekind_zeta_identities K k
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact spectral_character_approximation.dedekind_zeta_identities.dedekind_zeta_ratio_meromorphic_dedekind_zeta_identities

end dedekind_quotient

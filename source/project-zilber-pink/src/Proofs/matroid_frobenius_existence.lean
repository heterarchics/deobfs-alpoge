module

public import Proofs.mass_distribution_existence
public import Proofs.galois_matrix_unramified_prime
import Proofs.determinant_base_change_frobenius

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

theorem exists_matroid_with_sup_preservation_and_frobenius_compatibility : ∃ A : matroid_structure_entropy_decomposition_determinant_3, sup_preservation_prop A ∧ Field.frobenius_compatible A := by
  obtain ⟨m⟩ := base_case_mass_distribution_exists
  obtain ⟨m'⟩ := m.mass_distribution_instance_construction.nonempty_target
  obtain ⟨P⟩ := m'.nonempty_entropy_decomposition_determinant_4
  obtain ⟨Z⟩ := P.nonempty_entropy_decomposition_determinant_3
  obtain ⟨A, h1, h2⟩ := Z.exists_admissible_family_preserving_determinant
  exact ⟨A, h1, fun P _ _ _ _ t S => h2 P t S⟩

end additive_combinatorics_sieve

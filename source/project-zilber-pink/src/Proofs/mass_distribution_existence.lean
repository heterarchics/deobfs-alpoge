module

public import Proofs.additive_combinatorics_sieve_6
import Proofs.no_small_accuracy_approximation
import Proofs.empty_module_9
import Proofs.entropy_decomposition
import Proofs.prime_level_sup_preservation
import Proofs.entropy_divisibility
import Proofs.entropy_nonempty

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

theorem base_case_mass_distribution_exists : entropy_decomposition_determinant.exists_presentation_x :=
  let ⟨c⟩ := entropy_decomposition_determinant.circuit_complexity_encoding.no_small_accuracy_approximation_circuit_complexity_encoding.nonempty_under_h
  entropy_decomposition_determinant.indexed_norm_entropy_fiber.main_application_U c

theorem exists_object_satisfying_property : ∃ A : matroid_structure_entropy_decomposition_determinant_3, sup_preservation_prop A := by
  obtain ⟨m⟩ := base_case_mass_distribution_exists
  obtain ⟨m'⟩ := m.mass_distribution_instance_construction.nonempty_target
  obtain ⟨P⟩ := m'.nonempty_entropy_decomposition_determinant_4
  obtain ⟨Z⟩ := P.nonempty_entropy_decomposition_determinant_3
  exact Z.prime_level_sup_preservation

theorem auxiliary_prime_interval_condition_claim : prime_interval_and_condition_prop :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨fun h => ⟨h.prime_bound_3, h.eta_pos, h.eta_lt_quarter, h.lo_bound, h.hip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩⟩

theorem bounded_implies_main (f_prime_additive : ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A), d.good_curve_structure 2000) : hypothesis_structure_additive_combinatorics_sieve :=
  ⟨exists_object_satisfying_property, entropy_decomposition_determinant.nonempty_entropy_decomposition_determinant_5, f_prime_additive, auxiliary_prime_interval_condition_claim⟩

theorem main_result_unconditional_hypothesis_structure : hypothesis_structure_additive_combinatorics_sieve := bounded_implies_main additive_combinatorics_sieve.entropy_admissibility.divisibility_by_2000

end additive_combinatorics_sieve

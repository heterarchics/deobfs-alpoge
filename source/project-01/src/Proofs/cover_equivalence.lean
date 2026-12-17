import Proofs.smooth_cover_equivalence
import Proofs.spec_point_lattice_period
import Proofs.main_conjecture_holds
import Proofs.local_ring_reduction
import Proofs.diophantine_transfer_abelian
import Proofs.adic_divisibility_lattice
import Proofs.continuous_operator_lattice_transfer
import Proofs.quadratic_form_integrality
import Proofs.torsion_moduli_existence
import Proofs.proper_group_scheme_connected

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

theorem cover_equivalence_main_result : cover_equivalence_prop := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => realizability_main_theorem K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) := main_result_prime_avoidance hr main_conjecture_statement_holds_matrix_quadratic_forms_3 local_ring_reduction_to_complex_embeddings diophantine_transfer_abelian_varieties
    (holds_matrix_quadratic_forms_2 hr.two_le) (two_le_r_implies_property hr.two_le) p_adic_divisibility_main_result_wrapper
    (r_at_least_two_instance hr.two_le) abelian_variety_moduli_existence_matrix_quadratic_forms_2 K A w
  obtain ⟨E⟩ : Nonempty (padic_data w) := (axiom_bundle.nonempty_kz_exponential_property w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, geometrically_connected_from_proper_flat_matrix_quadratic_forms_2 φ, ⟨φ⟩⟩

end matrix_quadratic_forms_2

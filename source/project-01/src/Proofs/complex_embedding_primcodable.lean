import Proofs.padic_valuation_witness
import Proofs.root_sequence_encoding
import Proofs.computable_galois_enumeration_2
import Proofs.computable_complex_lift
import Proofs.hilbert_irreducibility_number_field

namespace number_field_discriminant_height_bounds

theorem primcodable_complex_embedding_exists : ∃ (_ : Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic) (_ : prime_ideal_containment_set.computable_ring) (e : valuation_transfer_main) (ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ),
    primcodable_structure e ∧ low_rank_decomposition_circuit_complexity_encoding_3 ε := by
  obtain ⟨_, h⟩ := primcodable_implies_main_result prime_witness_computable_instance
  obtain ⟨e, he⟩ := finite_split_primes_bound prime_witness_computable_instance list_aut_equiv_computable_pred_main
  obtain ⟨ε, hε⟩ := pi_T_nonzero_implies_sigma
  exact ⟨_, h, e, ε, ⟨h.add, h.mul, list_aut_equiv_computable_pred_main, he⟩, hε⟩

end number_field_discriminant_height_bounds

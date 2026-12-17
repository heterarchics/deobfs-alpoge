import Proofs.arith_formula_transfer
import Proofs.complex_embedding_primcodable

theorem galois_stabilizer_arithmetic.exists_enumerable_injection [Primcodable galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic] (add : Computable₂ fun a b : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic => a + b)
    (mul : Computable₂ fun a b : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic => a * b) : ∃ e, galois_stabilizer_arithmetic.computable_ring_with_prime_decomposition e := by
  have : number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_ring := ⟨add, mul⟩
  obtain ⟨e, he⟩ := number_field_discriminant_height_bounds.finite_split_primes_bound number_field_discriminant_height_bounds.prime_witness_computable_instance number_field_discriminant_height_bounds.list_aut_equiv_computable_pred_main
  exact ⟨e, number_field_discriminant_height_bounds.primcodable_structure.primcodable_implies_property (by first | exact he | exact ⟨add, mul, number_field_discriminant_height_bounds.list_aut_equiv_computable_pred_main, he⟩)⟩

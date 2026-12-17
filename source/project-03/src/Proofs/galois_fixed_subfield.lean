import Proofs.galois_stabilizer_p_adic

namespace galois_stabilizer_arithmetic.ideal_theory_prime

open Filter Height

theorem fixed_point_in_subfield (k : intermediate_field_Q_galois_stabilizer_arithmetic) {z : algebraic_closure_Q_galois_stabilizer_arithmetic} (h : ∀ g : stabilizer_of_intermediate_field k, g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end galois_stabilizer_arithmetic.ideal_theory_prime

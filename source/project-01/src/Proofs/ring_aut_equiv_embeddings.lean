import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.alg_closure_automorphisms
import Proofs.additive_spec_hom

namespace ring_automorphism_lifting

open galois_stabilizer_arithmetic
variable {p : ℕ} [Fact p.Prime]

theorem ring_aut_equiv_embeddings {Ω : Type} [Field Ω] [CharZero Ω] (e e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) :
    ∃ σ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω := e.toAlgebra
  have : IsScalarTower ℚ algebraic_closure_Q_galois_stabilizer_arithmetic Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes algebraic_closure_Q_galois_stabilizer_arithmetic z⟩

end ring_automorphism_lifting

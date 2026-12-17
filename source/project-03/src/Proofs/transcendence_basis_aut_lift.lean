import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.additive_spec_hom

namespace ring_automorphism_lifting

open galois_stabilizer_arithmetic
variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω}
variable [IsAlgClosed Ω]

theorem transcendence_basis_ring_aut_extension_ring_automorphism_lifting [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] {s : Set Ω} (hs : IsTranscendenceBasis algebraic_closure_Q_galois_stabilizer_arithmetic ((↑) : s → Ω))
    (τ : MvPolynomial s algebraic_closure_Q_galois_stabilizer_arithmetic ≃+* MvPolynomial s algebraic_closure_Q_galois_stabilizer_arithmetic) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem base_ring_aut_lifts (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω) (σ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis algebraic_closure_Q_galois_stabilizer_arithmetic Ω
  obtain ⟨ψ, h⟩ := transcendence_basis_ring_aut_extension_ring_automorphism_lifting hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end ring_automorphism_lifting

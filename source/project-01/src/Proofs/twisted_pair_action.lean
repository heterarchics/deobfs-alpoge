import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.theta_function_lattice_4
import Proofs.computable_function_closure
import Proofs.additive_spec_hom
import Proofs.symplectic_complex_fundamentals

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ axiom_bundle.valuation_ring_structure B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}

def real_span_lie {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ) (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end group_action_lifting.T

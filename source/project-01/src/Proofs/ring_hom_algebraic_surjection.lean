import Proofs.galois_stabilizer_p_adic

namespace ring_automorphism_lifting.K

open Complex ComplexConjugate
open galois_stabilizer_arithmetic

theorem ring_hom_surjects_onto_algebraic (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := e.toAlgebra
  have : IsScalarTower ℚ algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic x := (h.tower_top algebraic_closure_Q_galois_stabilizer_arithmetic).isIntegral
  exact minpoly.mem_range_of_degree_eq_one algebraic_closure_Q_galois_stabilizer_arithmetic x
    (IsAlgClosed.degree_eq_one_of_irreducible algebraic_closure_Q_galois_stabilizer_arithmetic (minpoly.irreducible h1))

end ring_automorphism_lifting.K

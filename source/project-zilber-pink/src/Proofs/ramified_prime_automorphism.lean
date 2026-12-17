import Proofs.sc_lower_bound_ackermann
import Proofs.self_referential_existence
import Proofs.valuation_conditions

theorem fast_growing_bounds_algebraic.J.sc_implies {F : J.Sc} {S : almost_complex_lattice_automorphic.zeta_measure_structure} (g : fast_growing_structure F) (h : M.existence_of_c_n F S) : X.existence_of_c_n F S := fun D R s e =>
  (h D R s e).imp fun _ c => ⟨c.1, D.n, s.2.1.1.trans (J.infl_le_one_step g R), c.2⟩

import Proofs.galois_stabilizer_p_adic

namespace galois_stabilizer_arithmetic

open Height

def up {M : intermediate_field_Q_galois_stabilizer_arithmetic} (p : Fin 6 → M × M) : Fin 6 → algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic := fun i => ((p i).1, (p i).2)

end galois_stabilizer_arithmetic

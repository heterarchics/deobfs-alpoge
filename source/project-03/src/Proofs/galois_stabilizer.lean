import Proofs.galois_stabilizer_arithmetic_2
import Proofs.computable_function_closure
import Proofs.spec_morphism_factorization

namespace galois_stabilizer_arithmetic

open NumberField
section
variable {F : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem property_downward_closed_galois_stabilizer_arithmetic {m m' : ℕ} {g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic} (h : exists_large_prime_power_condition m' g) (hm : m ≤ m') :
    exists_large_prime_power_condition m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end galois_stabilizer_arithmetic

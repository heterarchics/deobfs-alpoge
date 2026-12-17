import Proofs.galois_stabilizer_p_adic

namespace galois_stabilizer_arithmetic

def padic_norm_property_galois_stabilizer_arithmetic : Prop :=
  ∀ (k : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField k] (p : ℕ) [Fact p.Prime] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (z : algebraic_closure_Q_galois_stabilizer_arithmetic),
    (∀ g : stabilizer_of_intermediate_field k, p_adic_power_condition e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end galois_stabilizer_arithmetic

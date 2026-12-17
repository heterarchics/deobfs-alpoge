import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_norm_power
import Mathlib

namespace galois_stabilizer_arithmetic

open Height
section valuation_transfer_main
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

variable {k}

def padic_unit_norm (z : k) : Prop := ∀ ι : k →+* PadicAlgCl p, ‖ι z‖ = 1

end valuation_transfer_main

end galois_stabilizer_arithmetic

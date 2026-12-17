import Mathlib

namespace galois_stabilizer_arithmetic

open Height
section valuation_transfer_main
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def euler_product_convergence : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end valuation_transfer_main

end galois_stabilizer_arithmetic

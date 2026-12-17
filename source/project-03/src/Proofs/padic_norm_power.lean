import Mathlib

namespace galois_stabilizer_arithmetic

open Height
section ramification_filtration
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def euler_product_convergence : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end ramification_filtration

end galois_stabilizer_arithmetic

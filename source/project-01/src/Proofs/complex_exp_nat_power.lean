import Proofs.symplectic_complex_fundamentals

namespace ring_automorphism_lifting.K

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem complex_exp_mul_nat (t : ℂ) (n : ℕ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← exp_nat_mul, mul_left_comm]

end ring_automorphism_lifting.K

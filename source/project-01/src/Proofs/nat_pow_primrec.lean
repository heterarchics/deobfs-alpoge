import Mathlib

namespace galois_stabilizer_arithmetic.padic_norm_roots_of_unity

open NumberField IsDedekindDomain WithZero Module
open scoped nonZeroDivisors

theorem nat_pow_primrec_gaussian_theta_transformations : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {k : Type} [Field k] [NumberField k]
end galois_stabilizer_arithmetic.padic_norm_roots_of_unity

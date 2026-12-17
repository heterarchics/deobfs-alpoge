import Mathlib

namespace galois_stabilizer_arithmetic.padic_norm_roots_of_unity

open NumberField IsDedekindDomain WithZero Module
open scoped nonZeroDivisors

theorem primrec_two_nat_pow_exponential_and_computability_lemmas : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {k : Type} [Field k] [NumberField k]
end galois_stabilizer_arithmetic.padic_norm_roots_of_unity

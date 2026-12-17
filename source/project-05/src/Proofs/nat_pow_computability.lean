module
public import Proofs.diophantine_weierstrass_bound

@[expose] public section

namespace valuation_height_bounds_4

private theorem nat_pow_primrec_valuation_height_bounds_5_2 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_linear_function_valuation_height_bounds_5_2 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem bounding_function_three_power_computability : computability_of_bound_function := by
  intro C hC
  have index_membership : Computable fun n : ℕ => C (4 * n + 5) := hC.comp (computable_linear_function_valuation_height_bounds_5_2 4 5)
  have computable_expression : Computable fun n : ℕ => 3 * C (4 * n + 5) + 14 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 3) index_membership)
      (Computable.const 14)
  have h_computable_exp : Computable fun n : ℕ => 3 ^ (3 * C (4 * n + 5) + 14) :=
    nat_pow_primrec_valuation_height_bounds_5_2.to_comp.comp (Computable.const 3) computable_expression
  have h_computable_8 : Computable fun n : ℕ => (12 * n + 18) ^ 2 :=
    nat_pow_primrec_valuation_height_bounds_5_2.to_comp.comp (computable_linear_function_valuation_height_bounds_5_2 12 18) (Computable.const 2)
  exact Primrec.nat_mul.to_comp.comp h_computable_exp h_computable_8

end valuation_height_bounds_4

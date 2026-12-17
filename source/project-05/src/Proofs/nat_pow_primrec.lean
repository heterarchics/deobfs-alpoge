module
public import Proofs.fibonacci_ratio_bounds
public import Mathlib.Computability.Primrec.Basic

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace primitive_recursive_power

theorem nat_pow_primrec2_primrec_composite_bound : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem power_of_two_composite_is_primitive_recursive : Primrec power_of_two_composite := by
  unfold power_of_two_composite C_linear_expression k_squared_scaled
  have hsq : Primrec fun k : ℕ => (3600 * k) ^ 2 :=
    nat_pow_primrec2_primrec_composite_bound.comp (Primrec.nat_mul.comp (Primrec.const 3600) Primrec.id) (Primrec.const 2)
  have exp_nilpotent_intertiner : Primrec fun k : ℕ => 27 * (48 * (3600 * k) ^ 2 + 101) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 27)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 48) hsq) (Primrec.const 101)))
      (Primrec.const 2)
  exact nat_pow_primrec2_primrec_composite_bound.comp (Primrec.const 2) exp_nilpotent_intertiner

end primitive_recursive_power

open primitive_recursive_power in
public theorem primrec_namespace_instance_equal_sums_powers_main : primitive_recursive_power :=
  power_of_two_composite_is_primitive_recursive.to_comp

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

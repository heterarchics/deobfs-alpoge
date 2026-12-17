module
public import Proofs.twin_prime_gap_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace computable_nat_functions

theorem computable_linear_nat (a b : ℕ) : Computable fun j : ℕ => a * j + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computable_mul_of_computable_computable_nat_functions_2 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun j => f j * g j :=
  Primrec.nat_mul.to_comp.comp hf hg

end computable_nat_functions

open computable_nat_functions in
theorem computability_of_bound_coefficient_instance : computable_nat_functions := by
  intro K hK
  have hk : Computable fun j : ℕ => K (5 * j + 4) := hK.comp (computable_linear_nat 5 4)
  have transfer_prop_a : Computable fun j : ℕ => K (5 * j + 4) * K (5 * j + 4) := computable_mul_of_computable_computable_nat_functions_2 hk hk
  have tk_plus_one_le := computable_mul_of_computable_computable_nat_functions_2 transfer_prop_a transfer_prop_a
  have h := computable_mul_of_computable_computable_nat_functions_2 (computable_mul_of_computable_computable_nat_functions_2 (Computable.const 16) tk_plus_one_le) (computable_linear_nat 10 11)
  refine h.of_eq fun j => ?_
  simp only [bound_coefficient_K_j]
  ring

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

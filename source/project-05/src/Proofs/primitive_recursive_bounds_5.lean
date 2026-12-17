module
public import Proofs.computable_height_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

private theorem primrec_exponentiation : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem exponential_bound_param_is_primitive_recursive :
    Primrec fun x : ℕ × ℕ × ℕ => exponential_bound_param x.1 x.2.1 x.2.2 :=
  primrec_exponentiation.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

private theorem composite_bound_param_is_primitive_recursive :
    Primrec fun x : ℕ × ℕ × ℕ => composite_bound_param_computable_height_bound_parameters x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 40)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 2))
          (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 4) exponential_bound_param_is_primitive_recursive))
    (Primrec.const 4)).of_eq fun _ => rfl

theorem composite_bound_param_computability : computability_computable_height_bound_parameters_3 :=
  composite_bound_param_is_primitive_recursive.to_comp

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

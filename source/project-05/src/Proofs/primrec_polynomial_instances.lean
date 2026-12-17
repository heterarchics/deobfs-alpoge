module
public import Proofs.degree_bound_primitives

@[expose] public section

namespace bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main

namespace primrec_polynomials

theorem primrec_nat_square : Primrec fun d : ℕ => d * d :=
  Primrec.nat_mul.comp Primrec.id Primrec.id

theorem primrec_cubic_polynomial :
    Primrec fun d : ℕ => 2 * (d * d) * ((d * d) * (d * d) + d * d + d) + d * d :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_nat_square)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp primrec_nat_square primrec_nat_square) primrec_nat_square) Primrec.id))
    primrec_nat_square

end primrec_polynomials

open primrec_polynomials in
theorem primrec_namespace_instance_height_bound_framework_5 : primrec_polynomials :=
  Primrec.of_eq primrec_cubic_polynomial fun d => by unfold degree_bound_formula_height_bound_framework_5; ring

end bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main

module
public import Proofs.root_separation_bound
public import Proofs.iterate_factorial_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace computable_nat_functions_2

variable {α : Type*} [Primcodable α]

theorem computable_mul_height_and_lattice_definitions : Computable₂ fun a b : ℕ => a * b := Primrec.nat_mul.to_comp

theorem computable_add_height_and_lattice_definitions : Computable₂ fun a b : ℕ => a + b := Primrec.nat_add.to_comp

theorem computable_pow_height_and_lattice_definitions : Computable₂ fun a n : ℕ => a ^ n := bounded_height_framework.height_bound_implications.equal_sums_powers_main.primrec_exponentiation.to_comp

theorem nat_factorial_computable : Computable Nat.factorial := bounded_height_framework.height_bound_implications.equal_sums_powers_main.nat_factorial_primrec.to_comp

theorem computable_triple_apply_computable_nat_functions_3 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) {d H j : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hj : Computable j) :
    Computable fun a => exponential_bound_base_equal_sums_powers_main T (d a) (H a) (j a) := by
  have hT' : Computable fun a => T (d a + 1) (j a) :=
    hT.comp (computable_add_height_and_lattice_definitions.comp hd (Computable.const 1)) hj
  have h : Computable fun a => 3 ^ (d a * T (d a + 1) (j a) * (1 + H a)) :=
    computable_pow_height_and_lattice_definitions.comp (Computable.const 3)
      (computable_mul_height_and_lattice_definitions.comp (computable_mul_height_and_lattice_definitions.comp hd hT') (computable_add_height_and_lattice_definitions.comp (Computable.const 1) hH))
  exact h.of_eq fun _ => rfl

theorem computable_curried {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (factorial_shifted_bound T) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have h : Computable fun p : ℕ × ℕ =>
      exponential_bound_base_equal_sums_powers_main T p.1 (Nat.factorial (p.1 + 1)) p.2 + 1 :=
    computable_add_height_and_lattice_definitions.comp
      (computable_triple_apply_computable_nat_functions_3 hT hk
        (nat_factorial_computable.comp (computable_add_height_and_lattice_definitions.comp hk (Computable.const 1))) Computable.snd)
      (Computable.const 1)
  exact h.of_eq fun _ => rfl

end computable_nat_functions_2

open computable_nat_functions_2 in
theorem computable_namespace_instance_equal_sums_powers_main : computable_nat_functions_2 := by
  intro T hT
  have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hj : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
  have coefficients_realizable_as_mvpolynomials := computable_triple_apply_computable_nat_functions_3 hT hd hH hj
  have hshift := computable_curried hT
  refine ⟨coefficients_realizable_as_mvpolynomials, hshift, ?_, ?_⟩
  · have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have h : Computable fun p : ℕ × ℕ =>
        factorial_shifted_bound T p.1 (2 * p.2 + 1) ^ 2 * (p.1 + 1) ^ (2 * p.1) :=
      computable_mul_height_and_lattice_definitions.comp
        (computable_pow_height_and_lattice_definitions.comp
          (hshift.comp hk
            (computable_add_height_and_lattice_definitions.comp (computable_mul_height_and_lattice_definitions.comp (Computable.const 2) Computable.snd)
              (Computable.const 1)))
          (Computable.const 2))
        (computable_pow_height_and_lattice_definitions.comp (computable_add_height_and_lattice_definitions.comp hk (Computable.const 1))
          (computable_mul_height_and_lattice_definitions.comp (Computable.const 2) hk))
    exact h.of_eq fun _ => rfl
  · have h : Computable fun x : ℕ × ℕ × ℕ =>
        (x.1 + 1) * x.2.1 * exponential_bound_base_equal_sums_powers_main T x.1 x.2.1 x.2.2 :=
      computable_mul_height_and_lattice_definitions.comp
        (computable_mul_height_and_lattice_definitions.comp (computable_add_height_and_lattice_definitions.comp hd (Computable.const 1)) hH) coefficients_realizable_as_mvpolynomials
    exact h.of_eq fun _ => rfl

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

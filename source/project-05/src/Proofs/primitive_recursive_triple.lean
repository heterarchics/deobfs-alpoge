module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

private theorem primitive_recursive_triple :
    Primrec fun p : ℕ × ℕ × ℕ => threshold_bound_formula_equal_sums_powers_main p.1 p.2.1 p.2.2 := by
  unfold threshold_bound_formula_equal_sums_powers_main
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hκ : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hC : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have h4 : Primrec fun p : ℕ × ℕ × ℕ => 4 * p.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) hκ
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hk h4) hC) (Primrec.const 8)

theorem computable_triple_predicate_equal_sums_powers_main_2 : computable_triple_predicate_is_computable :=
  primitive_recursive_triple.to_comp

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

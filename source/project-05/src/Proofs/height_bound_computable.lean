module
public import Proofs.bounded_heights_computable

@[expose] public section

namespace valuation_height_bounds_4

private theorem primrec2_nat_pow_valuation_height_bounds_5 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem height_count_bound_is_primitive_recursive : Primrec₂ height_count_bound_valuation_height_bounds_5 := by
  have hd : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have left_kernel_of_one_minus_eps : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hc : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have moller_column_decomposition : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hd (hc 1)
  have h3 : Primrec fun p : ℕ × ℕ => 3 ^ p.2 := primrec2_nat_pow_valuation_height_bounds_5.comp (hc 3) left_kernel_of_one_minus_eps
  have h2 : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) := primrec2_nat_pow_valuation_height_bounds_5.comp (hc 2) moller_column_decomposition
  have h_sub_ne_zero : Primrec fun p : ℕ × ℕ => 9 ^ (p.1 * p.2) :=
    primrec2_nat_pow_valuation_height_bounds_5.comp (hc 9) (Primrec.nat_mul.comp hd left_kernel_of_one_minus_eps)
  have hbase : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h2 h_sub_ne_zero) (hc 1)
  have house_pow_le_pow_house : Primrec fun p : ℕ × ℕ => (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1) :=
    primrec2_nat_pow_valuation_height_bounds_5.comp hbase moller_column_decomposition
  have cubic_diophantine_bound_for_helper_fn : Primrec fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) :=
    Primrec.nat_mul.comp h3 (Primrec.nat_mul.comp hd house_pow_le_pow_house)
  exact cubic_diophantine_bound_for_helper_fn

theorem height_bound_is_computable : height_bound_computable_valuation_height_bounds_5 :=
  height_count_bound_is_primitive_recursive.to_comp

end valuation_height_bounds_4

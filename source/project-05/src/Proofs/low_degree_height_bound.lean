module
public import Proofs.height_bound_exponential

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

namespace real_value_lower_bounds

theorem one_le_radical_value (m : ℕ) : (1 : ℝ) ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m : ℝ) := by
  have h : 0 < diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m := Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  exact_mod_cast h

theorem one_le_max_abs {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have h' : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast h
  exact le_max_of_le_right h'

theorem d_minus_one_minus_fraction_nonpos {d : ℕ} (hd : d ≤ 1) (n : ℕ) : (d : ℝ) - 1 - 1 / ((n : ℝ) + 1) ≤ 0 := by
  have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

end real_value_lower_bounds

open real_value_lower_bounds in
theorem low_degree_height_bound_instance : real_value_lower_bounds := by
  intro f hd n a b kernel_nonzero
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp kernel_nonzero).1
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_max_abs hb) (d_minus_one_minus_fraction_nonpos hd n)
    _ ≤ _ := one_le_radical_value _

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

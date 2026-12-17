module
public import Proofs.resultant_bezout_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

theorem separable_poly_squarefree_bound_from_counting_and_radical (hR : prime_factor_power_product_bound) (hO : real_power_inequality_2) : separable_poly_squarefree_bound := by
  intro f H k hsep total_coeff_degree hH hk d hd
  have moller_column_decomposition : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  have hρ : (count_roots_mod_n f (d ^ k) : ℝ) ≤
      (factorial_power_bound_to_k f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hR f H k hsep total_coeff_degree hH hk d hd
  have hω : (f.natDegree : ℝ) ^ d.primeFactors.card ≤
      (tower_bound_computable_height_bound_parameters f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
    have h := hO f.natDegree 100 d (by norm_num) moller_column_decomposition
    simpa only [Nat.cast_ofNat] using h
  calc (count_roots_mod_n f (d ^ k) : ℝ)
      ≤ (factorial_power_bound_to_k f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := hρ
    _ ≤ (factorial_power_bound_to_k f.natDegree H k : ℝ) * ((tower_bound_computable_height_bound_parameters f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
    _ = ((factorial_power_bound_to_k f.natDegree H k * tower_bound_computable_height_bound_parameters f.natDegree 100 : ℕ) : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
        push_cast; ring

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

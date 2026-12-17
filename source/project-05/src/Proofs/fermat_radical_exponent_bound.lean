module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds

namespace radical_and_fermat_bounds

theorem radix_le_self {m : ℕ} (hm : m ≠ 0) : radical_diophantine_approximation_height_bounds m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by unfold radical_diophantine_approximation_height_bounds; exact Nat.prod_primeFactors_dvd m)

theorem radical_of_power (m : ℕ) {N : ℕ} (hN : N ≠ 0) : radical_diophantine_approximation_height_bounds (m ^ N) = radical_diophantine_approximation_height_bounds m := by
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_pow m hN]

theorem pow_le_pow_iff_le_radical_and_fermat_bounds {x z N : ℕ} (hN : N ≠ 0) (h : x ^ N ≤ z ^ N) : x ≤ z :=
  (Nat.pow_le_pow_iff_left hN).1 h

theorem fermat_solution_lower_bound {N X Y Z : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : X ^ N + Y ^ N = Z ^ N) : 2 ≤ Z := by
  by_contra morphism_evaluation_at_points
  have jac_det_field : Z ^ N ≤ 1 := pow_le_one₀ (Nat.zero_le Z) (by omega)
  have hX1 : 1 ≤ X ^ N := Nat.one_le_pow _ _ hX
  have h_r_bound_le_qy : 1 ≤ Y ^ N := Nat.one_le_pow _ _ hY
  omega

theorem exponent_bound_from_power_inequality {k N Z : ℕ} (morphism_evaluation_at_points : 2 ≤ Z) (h : Z ^ N ≤ k * Z ^ 6) : N < k + 7 := by
  by_contra hN
  replace hN : k + 7 ≤ N := Nat.le_of_not_lt hN
  have h_param_16 : 0 < Z ^ 6 := by positivity
  have hsplit : Z ^ N = Z ^ (N - 6) * Z ^ 6 := by
    rw [← pow_add]; congr 1; omega
  have h1 : Z ^ (N - 6) ≤ k := by
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_right h h_param_16
  have h2 : 2 ^ (N - 6) ≤ Z ^ (N - 6) := Nat.pow_le_pow_left morphism_evaluation_at_points _
  have h3 : 2 ^ (k + 1) ≤ 2 ^ (N - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end radical_and_fermat_bounds

open radical_and_fermat_bounds in
theorem main_result_140 : radical_and_fermat_bounds := by
  intro K hK N X Y Z hX hY hXY hsum hN
  have valuation_bound_submodule_2 : N ≠ 0 := by omega
  have hZ2 : 2 ≤ Z := fermat_solution_lower_bound hX hY hsum
  have hXZ : X ≤ Z := pow_le_pow_iff_le_radical_and_fermat_bounds valuation_bound_submodule_2 (by omega)
  have map_eq_target : Y ≤ Z := pow_le_pow_iff_le_radical_and_fermat_bounds valuation_bound_submodule_2 (by omega)
  have h := hK 0 (X ^ N) (Y ^ N) (Z ^ N) (by positivity) (by positivity)
    (Nat.Coprime.pow N N hXY) hsum
  have exp_nilpotent_intertiner : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [exp_nilpotent_intertiner, Real.rpow_natCast] at h
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds (X ^ N * Y ^ N * Z ^ N) ≤ Z ^ 3 := by
    rw [← mul_pow, ← mul_pow, radical_of_power _ valuation_bound_submodule_2]
    calc radical_diophantine_approximation_height_bounds (X * Y * Z) ≤ X * Y * Z := radix_le_self (by positivity)
      _ ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hXZ map_eq_target) le_rfl
      _ = Z ^ 3 := by ring
  have logHeight_nat_bound : Z ^ N ≤ K 0 * radical_diophantine_approximation_height_bounds (X ^ N * Y ^ N * Z ^ N) ^ 2 := by exact_mod_cast h
  have hbound : Z ^ N ≤ K 0 * Z ^ 6 := by
    calc Z ^ N ≤ K 0 * radical_diophantine_approximation_height_bounds (X ^ N * Y ^ N * Z ^ N) ^ 2 := logHeight_nat_bound
      _ ≤ K 0 * (Z ^ 3) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left delta_bound_hypothesis 2)
      _ = K 0 * Z ^ 6 := by ring
  have := exponent_bound_from_power_inequality hZ2 hbound
  omega

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

module
public import Proofs.resultant_bezout_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

namespace evaluation_power_bounds_2

theorem eval_nat_abs_bound (f : ℤ[X]) {H m X : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (hm : 1 ≤ m) (h_dvd_count : m ≤ X) :
    (f.eval ((m : ℕ) : ℤ)).natAbs ≤ (f.natDegree + 1) * H * X ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * (m : ℤ) ^ i).natAbs
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), H * X ^ f.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have hc : (f.coeff i).natAbs ≤ H := by
            have h := hH i
            rw [← Int.natCast_natAbs] at h
            exact_mod_cast h
          exact Nat.mul_le_mul hc ((Nat.pow_le_pow_left h_dvd_count i).trans
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    _ = (f.natDegree + 1) * H * X ^ f.natDegree := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

theorem power_submultiplicativity {A Y t : ℝ} (hA : 1 ≤ A) (hY : 0 ≤ Y) (height_eq_one_when_in_ring : t ≤ 1) :
    (A * Y) ^ t ≤ A * Y ^ t := by
  rw [Real.mul_rpow (by linarith) hY]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY _)
  calc A ^ t ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA height_eq_one_when_in_ring
    _ = A := Real.rpow_one A

end evaluation_power_bounds_2

open evaluation_power_bounds_2 in
theorem radical_power_implies_prime_factor_count_bound (hO : real_power_inequality_2) : evaluation_power_bounds_2 := by
  intro f H N hr hN hH m X hm h_dvd_count h0
  set r := f.natDegree with h_r_def
  set n := (f.eval ((m : ℕ) : ℤ)).natAbs with n_def
  have hn : 1 ≤ n := Int.natAbs_pos.mpr h0
  have hM : 1 ≤ 4 * r * N := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 4) hr) hN
    omega
  have h_comap_bound := hO 2 (4 * r * N) n hM hn
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h_reduction_bound : (0 : ℝ) < N := by exact_mod_cast hN
  have h_integral : (((4 * r * N : ℕ) : ℝ)) = 4 * r * N := by push_cast; ring
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ 1 / ((4 * r * N : ℕ) : ℝ) := by positivity
  have height_eq_one_when_in_ring : 1 / ((4 * r * N : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hM
  have hle : (n : ℝ) ≤ ((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r := by
    have h := eval_nat_abs_bound f hH hm h_dvd_count
    have h' : (n : ℝ) ≤ ((r + 1 : ℝ) * H) * (X : ℝ) ^ r := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA : (1 : ℝ) ≤ (r + 1 : ℝ) * (H + 1) := by
    have h1 : (1 : ℝ) ≤ r + 1 := by linarith
    have h2 : (1 : ℝ) ≤ H + 1 := by have := (Nat.cast_nonneg H : (0 : ℝ) ≤ H); linarith
    nlinarith
  have exp_nilpotent_intertiner : ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) = (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX, h_integral]
    congr 1
    field_simp
  have hC : (0 : ℝ) ≤ (tower_bound_computable_height_bound_parameters 2 (4 * r * N) : ℝ) := Nat.cast_nonneg _
  calc (2 : ℝ) ^ n.primeFactors.card
        ≤ (tower_bound_computable_height_bound_parameters 2 (4 * r * N) : ℝ) * (n : ℝ) ^ (1 / ((4 * r * N : ℕ) : ℝ)) := by
          simpa using h_comap_bound
    _ ≤ (tower_bound_computable_height_bound_parameters 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle height_of_finite_family_nonneg) hC
    _ ≤ (tower_bound_computable_height_bound_parameters 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (power_submultiplicativity hA (by positivity) height_eq_one_when_in_ring) hC
    _ = (tower_times_linear r H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
          rw [exp_nilpotent_intertiner, tower_times_linear]
          push_cast
          ring

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

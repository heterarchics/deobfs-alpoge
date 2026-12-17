module
public import Mathlib
public import Proofs.entropy_sqrt_inequalities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

namespace additive_combinatorics_sieve.sieve_entropy_norm_bounds

theorem asymptotic_inequality_for_large_T {T : ℝ} (hT : 100 ≤ T) :
    3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T) := by
  have valuation_subring_integral : 0 < T := by linarith
  set t := T⁻¹ with ht
  have height_of_finite_family_nonneg : 0 < t := inv_pos.mpr valuation_subring_integral
  have h_tendsto_3 : T * t = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have main_hypothesis_bundle_instance : t ≤ 1 / 100 := by
    rw [ht, one_div]; exact inv_anti₀ (by norm_num) hT
  have val_eq_one_3 : t ≤ 1 := by linarith
  have e2_of_zero : (T ^ 20)⁻¹ = t ^ 20 := (inv_pow T 20).symm
  have h_k_pos_2 : (T ^ 40)⁻¹ = t ^ 40 := (inv_pow T 40).symm
  have hf : mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T) ≤ 3 * t ^ 10 := by
    rw [h_k_pos_2]
    have h_bound_78 : t ^ 40 ≤ t := by
      simpa using pow_le_pow_of_le_one height_of_finite_family_nonneg.le val_eq_one_3 (by norm_num : 1 ≤ 40)
    have u_pow_pos : t ^ 19 ≤ t := by
      simpa using pow_le_pow_of_le_one height_of_finite_family_nonneg.le val_eq_one_3 (by norm_num : 1 ≤ 19)
    apply entropy_linear_bound_under_constraints (by positivity) (by positivity) (by linarith)
    · rw [← pow_mul]
    · have hs : t ^ 20 ≤ √(2 * t ^ 40) := by
        rw [show t ^ 40 = (t ^ 20) ^ 2 by ring]
        calc t ^ 20 = √((t ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ √(2 * (t ^ 20) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_pos height_of_finite_family_nonneg 20])
      have e : 2 * t ^ 40 * (2 * T) = 4 * t ^ 19 * t ^ 20 * (T * t) := by ring
      rw [e, h_tendsto_3]
      have : 4 * t ^ 19 ≤ 1 := by linarith
      have h_pow_le_pow_30 : 0 ≤ t ^ 20 := by positivity
      nlinarith
  have rational_in_zmultiples_implies_zero : 0 ≤ mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T) := Real.sqrt_nonneg _
  have hc1 : T ^ 3 ≤ (⌈T ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have norm_inv_two_complex_le_one : (⌈T ^ 3⌉₊ : ℝ) < T ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have implies_chain_step : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
  push_cast
  have h_ratio_bound_6 : 4 * (2 * T) / (2 * (⌈T ^ 3⌉₊ : ℝ)) ≤ 4 * t ^ 2 := by
    calc 4 * (2 * T) / (2 * (⌈T ^ 3⌉₊ : ℝ)) ≤ 4 * (2 * T) / (2 * T ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 4 * t ^ 2 := by rw [ht]; field_simp
  have h_fano_bound : 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) * ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T)) ≤
      80 * t ^ 16 + 480 * t ^ 6 := by
    have hA : 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) ≤ 80 * T ^ 4 := by nlinarith
    have hB : (T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T) ≤ t ^ 20 + 6 * t ^ 10 := by
      rw [e2_of_zero]; linarith
    have hB0 : 0 ≤ (T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T) := by positivity
    calc 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) * ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T))
        ≤ 80 * T ^ 4 * (t ^ 20 + 6 * t ^ 10) := mul_le_mul hA hB hB0 (by positivity)
      _ = 80 * t ^ 16 * (T * t) ^ 4 + 480 * t ^ 6 * (T * t) ^ 4 := by ring
      _ = 80 * t ^ 16 + 480 * t ^ 6 := by rw [h_tendsto_3]; ring
  have reduction_coordinate_height_dichotomy : t ^ 6 ≤ t ^ 2 * (1 / 100) ^ 4 := by
    rw [show t ^ 6 = t ^ 2 * t ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ height_of_finite_family_nonneg.le main_hypothesis_bundle_instance 4) (by positivity)
  have pow_k_eq_16 : t ^ 16 ≤ t ^ 6 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le val_eq_one_3 (by norm_num)
  have h_pow_le_pow_30 : t ^ 20 ≤ t ^ 6 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le val_eq_one_3 (by norm_num)
  have h2 : t ^ 2 ≤ t * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left main_hypothesis_bundle_instance height_of_finite_family_nonneg.le
  have hq : 1 / (4 * T) = t / 4 := by rw [ht]; field_simp
  rw [hq]
  linarith [e2_of_zero]

theorem sum_log_primes_le_two_T_sq {Ps : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) :
    ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2 := by
  have hcard : (Ps.card : ℝ) ≤ T + 1 := by
    have h1 : Ps.card ≤ (Finset.range (⌊T⌋₊ + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
      · intro P hP
        simp only [Finset.coe_range, Set.mem_Iio]
        have := Nat.le_floor (hPs P hP)
        omega
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Finset.card_range] at h1
    have h2 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
      push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ T)]
    exact le_trans (by exact_mod_cast h1) h2
  have hle : ∀ P ∈ Ps, Real.log P ≤ T := by
    intro P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    calc Real.log P ≤ Real.log T := Real.log_le_log hP0 (hPs P hP)
      _ ≤ T - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ T := by linarith
  calc ∑ P ∈ Ps, Real.log P ≤ Ps.card • T := Finset.sum_le_card_nsmul _ _ _ hle
    _ = Ps.card * T := nsmul_eq_mul _ _
    _ ≤ (T + 1) * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ 2 * T ^ 2 := by nlinarith

end additive_combinatorics_sieve.sieve_entropy_norm_bounds

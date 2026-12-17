module
public import Proofs.weight_function_validity
public import Proofs.limit_delta_constant_weight
public import Proofs.interval_indicator_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime]

theorem measure_scale_nat_pow (N : Finset (OnePoint (ZMod p))) (n : ℕ) (ω : ℝ≥0) :
    limit_delta_constant_weight N ((p : ℝ≥0) ^ n * ω) = (p : ℝ≥0) ^ n * limit_delta_constant_weight N ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    have h := (density_scaling N (fun _ => (p : ℝ≥0) ^ n * ω)).1
    rw [pow_succ', mul_assoc]
    rw [show limit_delta_constant_weight N ((p : ℝ≥0) * ((p : ℝ≥0) ^ n * ω)) = (p : ℝ≥0) * limit_delta_constant_weight N ((p : ℝ≥0) ^ n * ω) from h, ih,
      mul_assoc]

theorem measure_scale_int_pow (N : Finset (OnePoint (ZMod p))) (i : ℤ) (ω : ℝ≥0) :
    limit_delta_constant_weight N ((p : ℝ≥0) ^ i * ω) = (p : ℝ≥0) ^ i * limit_delta_constant_weight N ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using measure_scale_nat_pow N n ω
  · have h := measure_scale_nat_pow N n ((p : ℝ≥0) ^ (-(n : ℤ)) * ω)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul] at h
    rw [h, ← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]

theorem measure_upper_bounds (hp : 7 ≤ p) {ω : ℝ≥0} {i : ℤ} (h₁ : 2 * (p : ℝ) ^ i < 3 * ω)
    (h₂ : 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i) :
    (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) ≤ 3 * ω - 2 * (p : ℝ) ^ i ∧ (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) ≤ 4 * (p : ℝ) ^ i - 3 * ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (0 : ℝ) < (p : ℝ) ^ i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) i
  set ω' : ℝ≥0 := ((p : ℝ≥0) ^ i)⁻¹ * ω with h_omega_ge_half
  have hω : ω = (p : ℝ≥0) ^ i * ω' := by
    rw [h_omega_ge_half, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero i hp0), one_mul]
  have h_omega_prime_eq : (ω' : ℝ) = (ω : ℝ) / (p : ℝ) ^ i := by
    rw [h_omega_ge_half, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_zpow, NNReal.coe_natCast, inv_mul_eq_div]
  have hd : (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) = (p : ℝ) ^ i * limit_delta_constant_weight (small_primes_finset p) ω' := by
    conv_lhs => rw [hω]
    rw [measure_scale_int_pow, NNReal.coe_mul, NNReal.coe_zpow, NNReal.coe_natCast]
  have e1 : (p : ℝ) ^ i * (ω' : ℝ) = ω := by rw [h_omega_prime_eq]; field_simp
  have h_coeff_eq_15 : 2 < 3 * (ω' : ℝ) := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have h2' : 3 * (ω' : ℝ) < 4 := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have hw := (lipschitz_homomorphism_fiber_function.weight_formula_mid_range hp h_coeff_eq_15 h2' OnePoint.infty).1
  constructor
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_left (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_right (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith

theorem measure_inequality_mu_not_in_set (hp : 7 ≤ p) {η l μ : ℝ} (h_cc_nonzero : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hlo : 1 ≤ lo η l) (hhi : hi_expand η l ≤ p) (hμ1 : 1 ≤ μ) (hμp : μ < p) (hμ : μ ∉ holds_for_small_eta η l) {ω : ℝ≥0}
    (elim_mem_z_a : μ * ω ≤ l) : μ * ((3 * ω + limit_delta_constant_weight (small_primes_finset p) ω) / 2) ≤ l * (2 - η / 2) := by
  have h_log_ratio : lo η l = l * (1 - η / 4) := rfl
  have log_ratio_bound_snd : hi_expand η l = l * (1 + η / 2) := rfl
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hw : ∃ i : ℤ, 2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i
  · obtain ⟨i, h₁, h₂⟩ := hw
    obtain ⟨d1, d2⟩ := measure_upper_bounds hp h₁ h₂
    have m1 := mul_le_mul_of_nonneg_left d1 hμ0
    have double_poly_map := mul_le_mul_of_nonneg_left d2 hμ0
    have A : μ * ((3 * ω + limit_delta_constant_weight (small_primes_finset p) ω) / 2) ≤ 3 * l - μ * (p : ℝ) ^ i := by nlinarith
    have B : μ * ((3 * ω + limit_delta_constant_weight (small_primes_finset p) ω) / 2) ≤ 2 * (μ * (p : ℝ) ^ i) := by nlinarith
    by_contra hcon
    push_neg at hcon
    have hlt : μ * (p : ℝ) ^ i < hi_expand η l := by rw [log_ratio_bound_snd]; linarith
    have hgt : lo η l < μ * (p : ℝ) ^ i := by rw [h_log_ratio]; linarith
    rcases lt_trichotomy i 0 with kernel_preservation_bounded_height_polynomials_and_eigenform_existence | rfl | kernel_preservation_bounded_height_polynomials_and_eigenform_existence
    · have h3 : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1 (by omega)
      have h4 : (p : ℝ) * (p : ℝ) ^ (-1 : ℤ) = 1 := by
        rw [zpow_neg_one, mul_inv_cancel₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      have reduction_coordinate_height_dichotomy : μ * (p : ℝ) ^ (-1 : ℤ) < 1 := by
        have hq : (0 : ℝ) < (p : ℝ) ^ (-1 : ℤ) := zpow_pos (by linarith) _
        nlinarith
      linarith
    · simp only [zpow_zero, mul_one] at hlt hgt
      exact hμ ⟨hgt, hlt⟩
    · have h3 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hp1 (by omega)
      rw [zpow_one] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      nlinarith
  · push_neg at hw
    have h5 := upper_bound_card_three (small_primes_finset p) ω (special_set_card_three_modular_pair_constructions_3 hp) (fun i h => not_lt.2 (hw i h.1) h.2)
    have h_rank_bound : 5 * (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) ≤ 3 * ω := by exact_mod_cast h5
    have m := mul_le_mul_of_nonneg_left h_rank_bound hμ0
    have m' := mul_le_mul_of_nonneg_left hη hl.le
    nlinarith

theorem measure_equality_mu_in_set (hp : 7 ≤ p) {η l μ : ℝ} (h_cc_nonzero : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hμ : μ ∈ holds_for_small_eta η l) {ω : ℝ≥0} (hω : μ * ω = l) :
    μ * ((3 * ω + limit_delta_constant_weight (small_primes_finset p) ω) / 2) = min (3 * l - μ) (2 * μ) ∧ ∀ s, jac_times_prod (small_primes_finset p) ω s = s := by
  obtain ⟨h1, h2⟩ := hμ
  have h_log_ratio : lo η l = l * (1 - η / 4) := rfl
  have log_ratio_bound_snd : hi_expand η l = l * (1 + η / 2) := rfl
  rw [h_log_ratio] at h1
  rw [log_ratio_bound_snd] at h2
  have hμ0 : 0 < μ := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left hη hl.le
  have w_of_EE_identity : 2 < 3 * (ω : ℝ) := by nlinarith
  have w_of_WEx_identity : 3 * (ω : ℝ) < 4 := by nlinarith
  have hw := (lipschitz_homomorphism_fiber_function.weight_formula_mid_range hp w_of_EE_identity w_of_WEx_identity OnePoint.infty).1
  refine ⟨?_, fun s => (lipschitz_homomorphism_fiber_function.weight_formula_mid_range hp w_of_EE_identity w_of_WEx_identity s).2⟩
  rw [hw]
  rcases le_total (3 * (ω : ℝ) - 2) (4 - 3 * ω) with h | h
  · rw [min_eq_left h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_left (by nlinarith)]
    linear_combination 3 * hω
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_right (by nlinarith)]
    ring

end additive_combinatorics_sieve

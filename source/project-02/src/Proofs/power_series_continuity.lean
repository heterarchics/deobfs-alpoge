import Proofs.subalgebra_extension_existence

open Metric
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure

private lemma power_difference_bound_subalgebra_extension_existence {s s' : ℂ} (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50)
    (j : ℕ) : ‖s ^ j - s' ^ j‖ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsj : ‖s' ^ j‖ ≤ (1 / 50 : ℝ) ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs' j
    have hsplit : s ^ (j + 1) - s' ^ (j + 1) = (s ^ j - s' ^ j) * s + s' ^ j * (s - s') := by ring
    calc ‖s ^ (j + 1) - s' ^ (j + 1)‖
        ≤ ‖s ^ j - s' ^ j‖ * ‖s‖ + ‖s' ^ j‖ * ‖s - s'‖ := by
          rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ * (1 / 50) + (1 / 50 : ℝ) ^ j * ‖s - s'‖ := by
          gcongr
      _ = 50 * (((j + 1 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ (j + 1)) * ‖s - s'‖ := by
          push_cast; ring

private lemma power_series_continuity {p : ℕ → ℂ} (hp : ∀ j, ‖p j‖ ≤ 1) {s s' A A' : ℂ}
    (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50) (hA : HasSum (fun j => p j * s ^ j) A)
    (hA' : HasSum (fun j => p j * s' ^ j) A') : ‖A - A'‖ ≤ 2 * ‖s - s'‖ := by
  have h_geom_sum : HasSum (fun j : ℕ => 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j))
      (50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 50)
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)).mul_left (50 * ‖s - s'‖)
  have hle := (hA.sub hA').norm_le_of_bounded h_geom_sum fun j => by
    rw [← mul_sub, norm_mul]
    calc ‖p j‖ * ‖s ^ j - s' ^ j‖ ≤ 1 * (50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖) :=
          mul_le_mul (hp j) (power_difference_bound_subalgebra_extension_existence hs hs' j) (norm_nonneg _) zero_le_one
      _ = 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j) := by ring
  have complex_sign_to_zmod2 : 50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2) = 2500 / 2401 * ‖s - s'‖ := by
    ring
  have := norm_nonneg (s - s')
  linarith

private lemma laurent_shift_has_sum {y : ℂ⸨X⸩} {k : ℕ} {t a : ℂ} (ht : t ≠ 0)
    (hy : ∀ n < -(k : ℤ), y.coeff n = 0) (h : HasSum (fun n : ℤ => y.coeff n * t ^ n) a) :
    HasSum (fun j : ℕ => y.coeff ((j : ℤ) - k) * t ^ j) (a * t ^ k) := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - k) := fun i j hij => by
    simpa using hij
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ n ∉ Set.range (fun j : ℕ => (j : ℤ) - k), y.coeff n * t ^ n = 0 := by
    intro n hn
    have hlt : n < -(k : ℤ) := by
      by_contra independent_on_Z
      exact hn ⟨(n + k).toNat, by simp only; omega⟩
    simp [hy n hlt]
  have h' := ((hinj.hasSum_iff house_zero_eq_zero_house_function_and_theta_polynomials).mpr h).mul_right (t ^ k)
  convert h' using 2 with j
  simp only [Function.comp_apply]
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht)]

private lemma power_series_at_zero (p : ℕ → ℂ) : HasSum (fun j => p j * (0 : ℂ) ^ j) (p 0) := by
  convert hasSum_single (f := fun j => p j * (0 : ℂ) ^ j) 0 (fun j hj => by simp [hj]) using 1
  simp

theorem evaluation_uniqueness_in_small_ball : evaluation_uniqueness_small_ball := by
  intro k y z s s' a b hy hz hy_witness h_witness_141 hst
  obtain ⟨⟨h_closed_ball_subset, hs0⟩, hya, hzb⟩ := hst s (by simp)
  obtain ⟨⟨h_pair_decomposition, place_pos⟩, hst_result, h_z_in_ball⟩ := hst s' (by simp)
  rw [mem_ball_zero_iff] at h_closed_ball_subset h_pair_decomposition
  have hs : ‖s‖ ≤ 1 / 50 := h_closed_ball_subset.le
  have hs' : ‖s'‖ ≤ 1 / 50 := h_pair_decomposition.le
  have h_derivation_7 : s ≠ 0 := hs0
  have h_s_prime_ne_zero : s' ≠ 0 := place_pos
  set P : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - k) with hP
  set Q : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - (k + 1 : ℕ)) with hQ
  have hPb : ∀ j, ‖P j‖ ≤ 1 := fun j => hy_witness _
  have hQb : ∀ j, ‖Q j‖ ≤ 1 := fun j => h_witness_141 _
  have hP0 : P 0 = 1 := by simpa [hP] using hy.1
  have h_log_height_nonneg_2 : Q 0 = 1 := by simpa [hQ] using hz.1
  have h_im_symm := laurent_shift_has_sum h_derivation_7 hy.2 hya
  have h_has_sum_shift := laurent_shift_has_sum h_s_prime_ne_zero hy.2 hst_result
  have h_coeff_bounded_3 := laurent_shift_has_sum h_derivation_7 hz.2 hzb
  have h_shift_sum := laurent_shift_has_sum h_s_prime_ne_zero hz.2 h_z_in_ball
  have norm_nonneg_z : ‖(0 : ℂ)‖ ≤ 1 / 50 := by norm_num
  have of_target : ∀ {p : ℕ → ℂ} {u A : ℂ}, (∀ j, ‖p j‖ ≤ 1) → p 0 = 1 → ‖u‖ ≤ 1 / 50 →
      HasSum (fun j => p j * u ^ j) A → 24 / 25 ≤ ‖A‖ ∧ ‖A‖ ≤ 26 / 25 := by
    intro p u A hpb hp0 hu hA
    have h := power_series_continuity hpb hu norm_nonneg_z hA (power_series_at_zero p)
    rw [hp0, sub_zero] at h
    have h1 := norm_sub_norm_le A 1
    have h2 := norm_sub_norm_le 1 A
    rw [norm_sub_rev 1 A, norm_one] at h2
    rw [norm_one] at h1
    constructor <;> linarith
  obtain ⟨of_target_result, -⟩ := of_target hPb hP0 hs h_im_symm
  obtain ⟨-, h_result_18⟩ := of_target hPb hP0 hs' h_has_sum_shift
  obtain ⟨h_target_result, h_target_witness⟩ := of_target hQb h_log_height_nonneg_2 hs' h_shift_sum
  have h_d_le_ypow := power_series_continuity hPb hs hs' h_im_symm h_has_sum_shift
  have h_d_exists := power_series_continuity hQb hs hs' h_coeff_bounded_3 h_shift_sum
  have key : (s - s') * (a * s ^ k) * (b * s' ^ (k + 1)) =
      -(s' * ((a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
        a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1)))) := by
    ring
  have hnorm : ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ = ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) *
      (b * s' ^ (k + 1)) - a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ := by
    rw [← norm_mul (s - s'), ← norm_mul ((s - s') * (a * s ^ k)), key, norm_neg, norm_mul s']
  have bound_monotone_exponent : ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
      a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ ≤
      1 / 50 * (2 * ‖s - s'‖ * (26 / 25) + 26 / 25 * (2 * ‖s - s'‖)) := by
    refine mul_le_mul hs' ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
    rw [norm_mul (a * s ^ k - a * s' ^ k), norm_mul (a * s' ^ k)]
    gcongr
  have hlo : ‖s - s'‖ * (24 / 25) * (24 / 25) ≤ ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ := by
    gcongr
  have he := norm_nonneg (s - s')
  have house_zero_eq_zero_house_function_and_theta_polynomials : ‖s - s'‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp house_zero_eq_zero_house_function_and_theta_polynomials)

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure

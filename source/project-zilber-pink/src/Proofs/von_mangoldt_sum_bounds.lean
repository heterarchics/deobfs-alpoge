import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dirichlet_series_mangoldt
import Proofs.explicit_bound_expression
import Proofs.zeta_counting_bound
import Proofs.chebyshev_prime_bounds
import Proofs.log_integral_bounds
import Proofs.sum_integral_identity
import Proofs.integral_inv_sqrt_bounds

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private noncomputable def auxiliary_real_function (l n t : ℝ) : ℝ :=
  √t * (l * (4 / 25 * Real.log t + 5 / 2) +
        n * (Real.log t ^ 2 / 25 + 3 / 10 * Real.log t + 13 / 2) + 6) +
      (l + n + 1) * (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) +
      n * (7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t)

private lemma continuous_on_interval_integrable (f : ℝ → ℝ) (c y : ℝ) (h_smul_eq : c ≤ y)
    (hf : ∀ t, c ≤ t → t ≤ y → ContinuousAt f t) :
    IntervalIntegrable f MeasureTheory.volume c y := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le h_smul_eq] at ht
  exact (hf t ht.1 ht.2).continuousWithinAt

private lemma sum_b_minus_a_log_upper_bound (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (uniform_height_bound_for_large_k : ∀ k : ℕ, k.Prime → b k = a k * Real.log k) (t : ℝ) (ht : 1 ≤ t) :
    0 ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, b k - ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ∧
      ∑ k ∈ Finset.Iic ⌊t⌋₊, b k - ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ≤
        n * (7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t) := by
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun k _ => (hb k).1, ?_⟩
  have h1 := von_mangoldt_minus_theta_bound t ht
  rw [← Finset.sum_sub_distrib] at h1
  calc ∑ k ∈ Finset.Iic ⌊t⌋₊, (b k - a k * Real.log k)
      ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, n * (ArithmeticFunction.vonMangoldt k -
          if k.Prime then Real.log k else 0) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k.Prime
        · simp only [hk, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hk, uniform_height_bound_for_large_k k hk]; simp
        · simp only [hk, ite_false, sub_zero]; exact (hb k).2
    _ = n * ∑ k ∈ Finset.Iic ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k -
          if k.Prime then Real.log k else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

private lemma sum_a_log_approximates_t (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (uniform_height_bound_for_large_k : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ auxiliary_function_x l n 1 t + 2 * l * Real.log t)
    (t : ℝ) (ht : 16 ≤ t) :
    |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ auxiliary_real_function l n t := by
  obtain ⟨h0, h1⟩ := sum_b_minus_a_log_upper_bound a b n hn hb uniform_height_bound_for_large_k t (by linarith)
  have h2 := hψ t ht
  have h3 := counting_bound_with_log_t l n 1 t hl (by linarith) zero_le_one ht
  rw [abs_le] at h2 ⊢
  unfold auxiliary_real_function
  constructor <;> nlinarith

private lemma sum_a_log_error_bound_3nt (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (h_max_with_property : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (t : ℝ) (ht : 1 ≤ t) :
    |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ 3 * n * t := by
  have h0 : 0 ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (Real.log_natCast_nonneg k)
  have h1 : ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, b k :=
    Finset.sum_le_sum fun k _ => by linarith [(hb k).1]
  have h2 : ∑ k ∈ Finset.Iic ⌊t⌋₊, b k ≤
      n * ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => h_max_with_property k
  have h3 := chebyshev_psi_le_three_t t ht
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ n by linarith)
  rw [abs_le]; constructor <;> nlinarith

private lemma algebraic_fraction_decomposition_zeta_zero_counting_bounds (l n t s L r : ℝ) (hs : 0 < s) (hst : s * s = t) (hL : 0 < L) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * (t * r) * L)) /
        (t * L ^ 2) =
      n / 25 * (1 / s) + (4 / 25 * l + 3 / 10 * n) * (1 / (s * L)) +
        (5 / 2 * l + 13 / 2 * n + 6 + 7 / 5 * n) * (1 / (s * L ^ 2)) + 2 * n * (r / L) +
        (l + n + 1) * ((L ^ 2 / 50 + 16 / 5 * L + 20) / (t * L ^ 2)) := by
  subst hst
  field_simp
  ring

private lemma normalized_sum_a_log_error_bound (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (h_max_with_property : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (t : ℝ) (ht : 2 ≤ t) :
    |(∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2| ≤
      3 * n * (1 / Real.log t ^ 2) := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hden : 0 < t * Real.log t ^ 2 := by positivity
  have hft : (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t) / (t * Real.log t ^ 2) =
      (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2 := by
    rw [sub_div, div_mul_cancel_left₀ height_of_finite_family_nonneg.ne', one_div]
  rw [← hft, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ 3 * n * t :=
        sum_a_log_error_bound_3nt a b n hn ha hb h_max_with_property t (by linarith)
    _ = 3 * n * (1 / Real.log t ^ 2) * (t * Real.log t ^ 2) := by field_simp

private lemma normalized_sum_a_log_detailed_bound (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (uniform_height_bound_for_large_k : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ auxiliary_function_x l n 1 t + 2 * l * Real.log t)
    (t : ℝ) (ht : 16 ≤ t) :
    |(∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2| ≤
      n / 25 * (1 / √t) + (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
        (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
        2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
        (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) / (t * Real.log t ^ 2)) := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hden : 0 < t * Real.log t ^ 2 := by positivity
  have hs : 0 < √t := Real.sqrt_pos.mpr height_of_finite_family_nonneg
  have hsq : √t * √t = t := Real.mul_self_sqrt height_of_finite_family_nonneg.le
  have hr : t ^ (1 / 3 : ℝ) = t * t ^ (-(2 / 3) : ℝ) := by
    rw [show (1 / 3 : ℝ) = 1 + (-(2 / 3)) by norm_num, Real.rpow_add height_of_finite_family_nonneg, Real.rpow_one]
  have hft : (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t) / (t * Real.log t ^ 2) =
      (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2 := by
    rw [sub_div, div_mul_cancel_left₀ height_of_finite_family_nonneg.ne', one_div]
  have hX : 0 ≤ 1 / (√t * Real.log t ^ 2) := by positivity
  have h_n_le_x_2 := mul_nonneg (show 0 ≤ n by linarith) hX
  rw [← hft, abs_div, abs_of_pos hden]
  calc |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| / (t * Real.log t ^ 2)
      ≤ auxiliary_real_function l n t / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (sum_a_log_approximates_t a b l n hl hn hb uniform_height_bound_for_large_k hψ t ht) hden.le
    _ = n / 25 * (1 / √t) + (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
        (5 / 2 * l + 13 / 2 * n + 6 + 7 / 5 * n) * (1 / (√t * Real.log t ^ 2)) +
        2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
        (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) / (t * Real.log t ^ 2)) := by
      unfold auxiliary_real_function
      rw [hr]
      exact algebraic_fraction_decomposition_zeta_zero_counting_bounds l n t (√t) (Real.log t) (t ^ (-(2 / 3) : ℝ)) hs hsq hL
    _ ≤ _ := by nlinarith

theorem sum_a_approximates_main_term (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (imaginary_part_inequality : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (uniform_height_bound_for_large_k : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (h_max_with_property : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ auxiliary_function_x l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 16 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - alternating_bilinear_trace_nondegenerate x| ≤ explicit_bound_expression l n x := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by linarith
  have l_x_prime_eq : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨hint, hsum⟩ := Core.log_integral_estimates.sum_integral_identity a ha0 imaginary_part_inequality x hx2
  have h_one_le_pow_10 := Core.log_integral_estimates.log_integral_identity x hx2
  have hinv : ∀ y : ℝ, 2 ≤ y →
      IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume 2 y := by
    intro y hy
    apply continuous_on_interval_integrable _ 2 y hy
    intro t ht _
    have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    fun_prop (disch := first | assumption | exact pow_ne_zero _ hL | (intro h; linarith))
  have hf : IntervalIntegrable (fun t : ℝ => (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) /
      (t * Real.log t ^ 2) - 1 / Real.log t ^ 2) MeasureTheory.volume 2 x := hint.sub (hinv x hx2)
  have fiber_product_construction : ∑ k ∈ Finset.Iic ⌊x⌋₊, a k - alternating_bilinear_trace_nondegenerate x =
      (∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x +
        (∫ t in (2 : ℝ)..x, ((∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) -
          1 / Real.log t ^ 2)) + 2 / Real.log 2 := by
    rw [hsum, h_one_le_pow_10, intervalIntegral.integral_sub hint (hinv x hx2)]; ring
  rw [fiber_product_construction]
  set F : ℝ → ℝ := fun t => (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) -
    1 / Real.log t ^ 2 with h_theta_zero_linear
  have hA : |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x| ≤
      auxiliary_real_function l n x / Real.log x := by
    rw [abs_div, abs_of_pos l_x_prime_eq]
    exact div_le_div_of_nonneg_right (sum_a_log_approximates_t a b l n hl hn hb uniform_height_bound_for_large_k hψ x hx) l_x_prime_eq.le
  have hc : |2 / Real.log 2| ≤ 3 := by
    have h2 := Real.log_two_gt_d9
    have h2p : 0 < Real.log 2 := by linarith
    rw [abs_of_pos (by positivity), div_le_iff₀ h2p]
    linarith
  have union_subset_2 : Set.uIcc (2 : ℝ) 16 ⊆ Set.uIcc 2 x := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le hx2]
    exact Set.Icc_subset_Icc le_rfl hx
  have h_ball_subset_4 : Set.uIcc (16 : ℝ) x ⊆ Set.uIcc 2 x := by
    rw [Set.uIcc_of_le hx, Set.uIcc_of_le hx2]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have h1 : IntervalIntegrable (fun t => |F t|) MeasureTheory.volume 2 16 := hf.abs.mono_set union_subset_2
  have h2 : IntervalIntegrable (fun t => |F t|) MeasureTheory.volume 16 x := hf.abs.mono_set h_ball_subset_4
  have hI1 : ∫ t in (2 : ℝ)..16, |F t| ≤ 33 * n := by
    calc ∫ t in (2 : ℝ)..16, |F t| ≤ ∫ t in (2 : ℝ)..16, 3 * n * (1 / Real.log t ^ 2) := by
          apply intervalIntegral.integral_mono_on (by norm_num) h1 ((hinv 16 (by norm_num)).const_mul _)
          intro t ht
          exact normalized_sum_a_log_error_bound a b n hn ha hb h_max_with_property t ht.1
      _ = 3 * n * ∫ t in (2 : ℝ)..16, 1 / Real.log t ^ 2 := intervalIntegral.integral_const_mul _ _
      _ ≤ 3 * n * 11 :=
          mul_le_mul_of_nonneg_left integral_inv_log_sq_from_2_to_16 (by positivity)
      _ = 33 * n := by ring
  have hI2 : ∫ t in (16 : ℝ)..x, |F t| ≤
      n / 25 * (2 * √x) +
        (4 / 25 * l + 3 / 10 * n) * (4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16) +
        (5 / 2 * l + 8 * n + 6) *
          (8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2) +
        2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) +
        (l + n + 1) * (Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) +
          20 / Real.log 16) := by
    have hS : ∫ t in (16 : ℝ)..x, (n / 25 * (1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
          2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2))) =
        n / 25 * (∫ t in (16 : ℝ)..x, 1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (∫ t in (16 : ℝ)..x, 1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (∫ t in (16 : ℝ)..x, 1 / (√t * Real.log t ^ 2)) +
          2 * n * (∫ t in (16 : ℝ)..x, t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * (∫ t in (16 : ℝ)..x, (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2)) := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_add, intervalIntegral.integral_add]
      · simp only [intervalIntegral.integral_const_mul]
      all_goals
        apply continuous_on_interval_integrable _ 16 x hx
        intro t ht _
        have height_of_finite_family_nonneg : t ≠ 0 := by intro h; linarith
        have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hL2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ hL
        have hsL : √t * Real.log t ≠ 0 := mul_ne_zero hs hL
        have h_sqrt_log_ne_zero : √t * Real.log t ^ 2 ≠ 0 := mul_ne_zero hs hL2
        have t_log_sq_ne_zero : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero height_of_finite_family_nonneg hL2
        fun_prop (disch := first | assumption | exact Or.inl height_of_finite_family_nonneg)
    have h_weight_bound : IntervalIntegrable (fun t : ℝ => n / 25 * (1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
          2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2))) MeasureTheory.volume 16 x := by
      apply continuous_on_interval_integrable _ 16 x hx
      intro t ht _
      have height_of_finite_family_nonneg : t ≠ 0 := by intro h; linarith
      have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hL2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ hL
      have hsL : √t * Real.log t ≠ 0 := mul_ne_zero hs hL
      have h_sqrt_log_ne_zero : √t * Real.log t ^ 2 ≠ 0 := mul_ne_zero hs hL2
      have t_log_sq_ne_zero : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero height_of_finite_family_nonneg hL2
      fun_prop (disch := first | assumption | exact Or.inl height_of_finite_family_nonneg)
    have hmono := intervalIntegral.integral_mono_on hx h2 h_weight_bound
      (fun t ht => normalized_sum_a_log_detailed_bound a b l n hl hn hb uniform_height_bound_for_large_k hψ t ht.1)
    rw [hS] at hmono
    have bound_iterated : ∫ t in (16 : ℝ)..x, 1 / √t ≤ 2 * √x := by
      have h := Core.log_integral_estimates.integral_inv_sqrt_le_two_sqrt x hx2
      have ia : IntervalIntegrable (fun t : ℝ => 1 / √t) MeasureTheory.volume 2 16 := by
        apply continuous_on_interval_integrable _ 2 16 (by norm_num)
        intro t ht _
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        fun_prop (disch := assumption)
      have ib : IntervalIntegrable (fun t : ℝ => 1 / √t) MeasureTheory.volume 16 x := by
        apply continuous_on_interval_integrable _ 16 x hx
        intro t ht _
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        fun_prop (disch := assumption)
      have hnn : 0 ≤ ∫ t in (2 : ℝ)..16, 1 / √t :=
        intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by positivity)
      rw [← intervalIntegral.integral_add_adjacent_intervals ia ib] at h
      linarith
    have k_leq_R_bound := integral_inv_sqrt_log_upper_bound x hx
    have card_le_two_pow_T := integral_inv_sqrt_log_sq_bound x hx
    have block_matrix_assembly := integral_pow_neg_two_thirds_log_bound x hx
    have le_two_pow_T := integral_log_poly_over_t_log_sq_bound x hx
    have c1 := mul_le_mul_of_nonneg_left bound_iterated (show 0 ≤ n / 25 by linarith)
    have c2 := mul_le_mul_of_nonneg_left k_leq_R_bound (show 0 ≤ 4 / 25 * l + 3 / 10 * n by linarith)
    have abs_le_one_cases := mul_le_mul_of_nonneg_left card_le_two_pow_T (show 0 ≤ 5 / 2 * l + 8 * n + 6 by linarith)
    have main_result_step_three := mul_le_mul_of_nonneg_left block_matrix_assembly (show 0 ≤ 2 * n by linarith)
    have linear_bound_coefficient := mul_le_mul_of_nonneg_left le_two_pow_T (show 0 ≤ l + n + 1 by linarith)
    linarith
  have hI : |∫ t in (2 : ℝ)..x, F t| ≤ 33 * n + (n / 25 * (2 * √x) +
        (4 / 25 * l + 3 / 10 * n) * (4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16) +
        (5 / 2 * l + 8 * n + 6) *
          (8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2) +
        2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) +
        (l + n + 1) * (Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) +
          20 / Real.log 16)) := by
    calc |∫ t in (2 : ℝ)..x, F t| ≤ ∫ t in (2 : ℝ)..x, |F t| :=
          intervalIntegral.abs_integral_le_integral_abs hx2
      _ = (∫ t in (2 : ℝ)..16, |F t|) + ∫ t in (16 : ℝ)..x, |F t| :=
          (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      _ ≤ _ := add_le_add hI1 hI2
  have log_pow_bound : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have reduction_coordinate_height_dichotomy : 2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) ≤ 11 / 5 * n * x ^ (1 / 3 : ℝ) := by
    have h2 := Real.log_two_gt_d9
    have pow_k_eq_16 : 0 < Real.log 16 := by rw [log_pow_bound]; linarith
    have hq : 3 / Real.log 16 ≤ 11 / 10 := by
      rw [div_le_iff₀ pow_k_eq_16, log_pow_bound]; linarith
    have hxq : 0 ≤ n * x ^ (1 / 3 : ℝ) := mul_nonneg quadratic_form_real_part_nonnegativity (by positivity)
    nlinarith
  have distance_triangle_ineq : |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x +
      (∫ t in (2 : ℝ)..x, F t) + 2 / Real.log 2| ≤
      |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x| +
        |∫ t in (2 : ℝ)..x, F t| + |2 / Real.log 2| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  unfold explicit_bound_expression
  unfold auxiliary_real_function at hA
  linarith

end zeta_zero_counting_bounds
end invariant_function_structure

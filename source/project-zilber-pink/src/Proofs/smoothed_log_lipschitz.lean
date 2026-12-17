module

public import Proofs.laplace_transform_shift
public import Proofs.exponential_sum_linearity
public import Proofs.cutoff_function_bounds

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology NumberField


theorem lipschitz_on_with_bounded_coefficients {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (smoothed_log_integral a α) (Set.Ici 0) :=
  ⟨2, (lipschitz_series_exp_weighted ha ha' hα hα').lipschitzOnWith⟩

theorem laplace_transform_prime_sum_formula {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (smoothed_log_integral a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  rw [laplace_transform_remainder_identity ha ha' hs, laplace_transform_shift ha ha' hs,
    mellin_prime_sum_identity ha ha' (w := s + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)]

theorem prime_sum_approximation_error_bound {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ C : ℝ, ∀ x x' : ℝ, 1 ≤ x → x ≤ x' →
      |third_order_smoothed_derivative a α (Real.log x') - third_order_smoothed_derivative a α (Real.log x) -
          ((∑' p : Nat.Primes, a p * Real.log p *
              (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x')) -
            4 * α * Real.log (x' / x))| ≤ C / x := by
  refine ⟨0, fun x x' hx hxx => ?_⟩
  rw [difference_of_smoothed_prime_sums ha ha' hα hα' hx hxx, sub_self, abs_zero, zero_div]

theorem additive_over_finset_additive_combinatorics_sieve {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    third_order_smoothed_derivative (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, third_order_smoothed_derivative (a i) (α i) t := by
  have hL : ∀ i, LipschitzWith 2 (smoothed_log_integral (a i) (α i)) := fun i =>
    lipschitz_series_exp_weighted (ha i) (ha' i) (hα i) (hα' i)
  unfold third_order_smoothed_derivative
  rw [show smoothed_log_integral (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) =
      fun v => ∑ i ∈ s, smoothed_log_integral (a i) (α i) v from
    funext fun v => sum_linearity_additive_combinatorics_sieve_4 s a α v]
  exact sum_linearity_additive_combinatorics_sieve_2 s (fun k => by fin_cases k <;> norm_num) hL ht

theorem exists_limit_with_exp_decay_bound {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, ∀ t : ℝ, 1 ≤ t → |third_order_smoothed_derivative a 0 t - ℓ| ≤ C * t * rexp (-t) := by
  set s := hfin.toFinset
  refine ⟨third_order_smoothed_derivative a 0 0 + ∑ n ∈ s, (if n.Prime then
      a n * (Real.log n * (integrated_cutoff_function (1 / n) / 1)) else 0),
    5 * ∑ n ∈ s, Real.log n, fun t ht => ?_⟩
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have fiber_product_construction := difference_of_smoothed_prime_sums ha ha' le_rfl zero_le_one (x := 1) (x' := rexp t)
    le_rfl (Real.one_le_exp height_of_finite_family_nonneg)
  rw [Real.log_one, Real.log_exp] at fiber_product_construction
  have height_one_spectrum_of_maximal : ∑' p : Nat.Primes, a p * Real.log p * (integrated_cutoff_function (1 / p) / 1 -
      integrated_cutoff_function (rexp t / p) / rexp t) =
      ∑ n ∈ s, if n.Prime then a n * (Real.log n * (integrated_cutoff_function (1 / n) / 1 -
        integrated_cutoff_function (rexp t / n) / rexp t)) else 0 := by
    rw [← tsum_primes_finite_support hfin]
    exact tsum_congr fun p => by ring
  have key : ∀ n : ℕ, (if n.Prime then a n * (Real.log n * (integrated_cutoff_function (1 / n) / 1 -
      integrated_cutoff_function (rexp t / n) / rexp t)) else 0) =
      (if n.Prime then a n * (Real.log n * (integrated_cutoff_function (1 / n) / 1)) else 0) -
      (if n.Prime then a n * (Real.log n * (integrated_cutoff_function (rexp t / n) / rexp t))
        else 0) := fun n => by
    split_ifs
    · ring
    · ring
  rw [height_one_spectrum_of_maximal, Finset.sum_congr rfl fun n _ => key n, Finset.sum_sub_distrib] at fiber_product_construction
  have hS : third_order_smoothed_derivative a 0 t - (third_order_smoothed_derivative a 0 0 + ∑ n ∈ s,
      (if n.Prime then a n * (Real.log n * (integrated_cutoff_function (1 / n) / 1)) else 0)) =
      -∑ n ∈ s, (if n.Prime then
        a n * (Real.log n * (integrated_cutoff_function (rexp t / n) / rexp t)) else 0) := by
    linarith
  rw [hS, abs_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have he : 0 < rexp t := Real.exp_pos t
  split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_lt.le
    have hy0 : 0 ≤ rexp t / n := div_nonneg he.le (by linarith)
    have specialization_transfer_preservation_polynomial_evaluation_and_n : rexp t / n ≤ rexp t := div_le_self he.le hn1
    have hk := abs_integrated_cutoff_function_bound            hy0 specialization_transfer_preservation_polynomial_evaluation_and_n height_of_finite_family_nonneg
    rw [abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_nonneg hl, Real.exp_neg]
    have imaginary_part_inequality : |a n| ≤ 1 := by rw [abs_of_nonneg (ha n)]; exact ha' n
    calc |a n| * (Real.log n * (|integrated_cutoff_function (rexp t / n)| / rexp t))
        ≤ 1 * (Real.log n * ((4 + t) / rexp t)) := by
          gcongr
      _ ≤ 5 * Real.log n * t * (rexp t)⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
          have hi : 0 ≤ (rexp t)⁻¹ := inv_nonneg.mpr he.le
          nlinarith [mul_nonneg hl hi]
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) height_of_finite_family_nonneg) (Real.exp_pos _).le

end additive_combinatorics_sieve

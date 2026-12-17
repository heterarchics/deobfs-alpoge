import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.real_gamma_log_derivative

namespace invariant_function_structure
namespace Core
namespace gamma_log_derivative

open Complex Filter Topology MeasureTheory

private lemma real_part_complex_fraction_identity (σ t : ℝ) (k : ℕ) :
    ((1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + ((σ : ℂ) + (t : ℂ) * I))) / 2).re =
      (1 / ((k : ℝ) + 1) - 2 * (2 * k + σ) / ((2 * k + σ) ^ 2 + t ^ 2)) / 2 := by
  have h1 : (1 / ((k : ℂ) + 1)) = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  have h2 : 2 * (k : ℂ) + ((σ : ℂ) + (t : ℂ) * I) = ((2 * k + σ : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  rw [h1, h2]
  simp [Complex.div_re, Complex.normSq_apply]
  ring

private lemma core_real_part_bound (σ t : ℝ) (k : ℕ) (h₂ : 2 ≤ σ) (h₃ : σ ≤ 3) :
    (1 / ((k : ℝ) + 1) - 2 * (2 * k + σ) / ((2 * k + σ) ^ 2 + t ^ 2)) / 2 ≤
      (1 / (((k : ℝ) + 1) * (2 * k + 3)) +
        t ^ 2 / (((k : ℝ) + 1) * (4 * ((k : ℝ) + 1) ^ 2 + t ^ 2))) / 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have ha : (0 : ℝ) < 2 * k + σ := by linarith
  have hat : (0 : ℝ) < (2 * k + σ) ^ 2 + t ^ 2 := by positivity
  have e : 1 / ((k : ℝ) + 1) - 2 * (2 * k + σ) / ((2 * k + σ) ^ 2 + t ^ 2) =
      (1 / ((k : ℝ) + 1) - 2 / (2 * k + σ)) +
        2 * t ^ 2 / ((2 * k + σ) * ((2 * k + σ) ^ 2 + t ^ 2)) := by
    field_simp
    ring
  have bound_iterated : 1 / ((k : ℝ) + 1) - 2 / (2 * k + σ) ≤ 1 / (((k : ℝ) + 1) * (2 * k + 3)) := by
    rw [div_sub_div _ _ hn.ne' ha.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk (by linarith : (0:ℝ) ≤ 3 - σ), mul_nonneg hk hk,
      mul_nonneg (mul_nonneg hk hk) (by linarith : (0:ℝ) ≤ 3 - σ),
      mul_nonneg (by linarith : (0:ℝ) ≤ σ - 2) (by linarith : (0:ℝ) ≤ 3 - σ)]
  have k_leq_R_bound : 2 * t ^ 2 / ((2 * k + σ) * ((2 * k + σ) ^ 2 + t ^ 2)) ≤
      t ^ 2 / (((k : ℝ) + 1) * (4 * ((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
    have hq : 2 * ((k : ℝ) + 1) * (4 * ((k : ℝ) + 1) ^ 2 + t ^ 2) ≤
        (2 * k + σ) * ((2 * k + σ) ^ 2 + t ^ 2) := by
      have h1 : 2 * ((k : ℝ) + 1) ≤ 2 * k + σ := by linarith
      have h2 : 4 * ((k : ℝ) + 1) ^ 2 + t ^ 2 ≤ (2 * k + σ) ^ 2 + t ^ 2 := by nlinarith
      exact mul_le_mul h1 h2 (by positivity) ha.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg t)]
  rw [e]
  linarith

private lemma sum_inverse_product_bound (M : ℕ) :
    ∑ k ∈ Finset.range M, 1 / (((k : ℝ) + 1) * (2 * k + 3)) ≤ 1 - 1 / ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : 1 / (((m : ℝ) + 1) * (2 * m + 3)) ≤ 1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hm hm]
    linarith

private lemma sum_t2_over_quadratic_bound (t : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, t ^ 2 / (((k : ℝ) + 1) * (4 * ((k : ℝ) + 1) ^ 2 + t ^ 2)) ≤
      t ^ 2 / (4 + t ^ 2) + Real.log (4 + t ^ 2) / 2 - Real.log 2 := by
  set f : ℝ → ℝ := fun y => t ^ 2 / (y * (4 * y ^ 2 + t ^ 2)) with hf
  have hM : (1 : ℝ) ≤ 1 + M := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hanti : AntitoneOn f (Set.Icc 1 (1 + M)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := by linarith [hx.1]
    simp only [hf]
    apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
    have : x ^ 2 ≤ y ^ 2 := by nlinarith
    exact mul_le_mul hxy (by linarith) (by positivity) (by linarith)
  have hint := hanti.sum_le_integral
  have h_nondeg_jacobian_lift : ∫ x in (1 : ℝ)..1 + M, f x =
      (Real.log (1 + M) - Real.log (4 * (1 + M) ^ 2 + t ^ 2) / 2) -
        (Real.log 1 - Real.log (4 * 1 ^ 2 + t ^ 2) / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.log x - Real.log (4 * x ^ 2 + t ^ 2) / 2) ?_ ?_
    · intro x hx
      rw [Set.uIcc_of_le hM] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hq : 0 < 4 * x ^ 2 + t ^ 2 := by positivity
      have d1 := Real.hasDerivAt_log hx0.ne'
      have n_k_plus_deriv_le_degree_bound : HasDerivAt (fun y => 4 * y ^ 2 + t ^ 2) (8 * x) x := by
        have h4 := ((hasDerivAt_pow 2 x).const_mul 4).add_const (t ^ 2)
        convert h4 using 1
        push_cast
        ring
      have d2 := n_k_plus_deriv_le_degree_bound.log hq.ne'
      have key : HasDerivAt (fun y => Real.log y - Real.log (4 * y ^ 2 + t ^ 2) / 2)
          (x⁻¹ - 8 * x / (4 * x ^ 2 + t ^ 2) / 2) x := d1.sub (d2.div_const 2)
      convert key using 1
      show t ^ 2 / (x * (4 * x ^ 2 + t ^ 2)) = _
      field_simp
      ring
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le hM] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      positivity
  have hnn : ∀ k : ℕ, 0 ≤ f ((k : ℝ) + 1) := fun k => by simp only [hf]; positivity
  have hsplit : ∑ k ∈ Finset.range M, f ((k : ℝ) + 1) ≤
      ∑ k ∈ Finset.range (M + 1), f ((k : ℝ) + 1) := by
    rw [Finset.sum_range_succ]
    linarith [hnn M]
  rw [Finset.sum_range_succ'] at hsplit
  have heq : ∑ i ∈ Finset.range M, f (1 + ((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range M, f (((i + 1 : ℕ) : ℝ) + 1) :=
    Finset.sum_congr rfl (fun i _ => by rw [add_comm])
  have h0 : f (((0 : ℕ) : ℝ) + 1) = t ^ 2 / (4 + t ^ 2) := by simp only [hf]; norm_num
  have hL : Real.log (4 * (1 + (M : ℝ)) ^ 2) = 2 * Real.log 2 + 2 * Real.log (1 + M) := by
    rw [show (4 : ℝ) * (1 + M) ^ 2 = (2 * (1 + M)) ^ 2 by ring, Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    push_cast
    ring
  have hle : Real.log (4 * (1 + (M : ℝ)) ^ 2) ≤ Real.log (4 * (1 + M) ^ 2 + t ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg t])
  show ∑ k ∈ Finset.range M, f ((k : ℝ) + 1) ≤ _
  rw [h0, ← heq] at hsplit
  rw [h_nondeg_jacobian_lift] at hint
  simp only [Real.log_one, one_pow, mul_one] at hint
  linarith

theorem log_deriv_gamma_real_bound (σ t : ℝ) (h₂ : 2 ≤ σ) (h₃ : σ ≤ 3) :
    (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re ≤ Real.log (|t| + 2) / 2 := by
  have hs : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by simp; linarith
  have h := real_gamma_log_series_expansion _ hs
  have hasFDeriv_re_of_hasDerivAt := ((Complex.hasSum_iff _ _).mp h).1
  simp only [real_part_complex_fraction_identity σ t] at hasFDeriv_re_of_hasDerivAt
  have h_neg_re_le_norm : (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I) + (Real.log Real.pi : ℂ) / 2 +
      (Real.eulerMascheroniConstant : ℂ) / 2).re =
      (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re + Real.log Real.pi / 2 +
        Real.eulerMascheroniConstant / 2 := by
    simp [Complex.add_re]
  rw [h_neg_re_le_norm] at hasFDeriv_re_of_hasDerivAt
  have hbound : (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re + Real.log Real.pi / 2 +
      Real.eulerMascheroniConstant / 2 ≤
      (1 + (t ^ 2 / (4 + t ^ 2) + Real.log (4 + t ^ 2) / 2 - Real.log 2)) / 2 := by
    apply le_of_tendsto' hasFDeriv_re_of_hasDerivAt.tendsto_sum_nat
    intro M
    calc _ ≤ ∑ k ∈ Finset.range M, (1 / (((k : ℝ) + 1) * (2 * k + 3)) +
          t ^ 2 / (((k : ℝ) + 1) * (4 * ((k : ℝ) + 1) ^ 2 + t ^ 2))) / 2 :=
          Finset.sum_le_sum (fun k _ => core_real_part_bound σ t k h₂ h₃)
      _ = (∑ k ∈ Finset.range M, 1 / (((k : ℝ) + 1) * (2 * k + 3)) +
          ∑ k ∈ Finset.range M, t ^ 2 / (((k : ℝ) + 1) * (4 * ((k : ℝ) + 1) ^ 2 + t ^ 2))) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ _ := by
          have a1 := sum_inverse_product_bound M
          have a2 := sum_t2_over_quadratic_bound t M
          have a3 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
          linarith
  have hf1 : t ^ 2 / (4 + t ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have nonvanishing_log_representation : Real.log (4 + t ^ 2) ≤ 2 * Real.log (|t| + 2) := by
    have hp := Real.log_pow (|t| + 2) 2
    push_cast at hp
    rw [← hp]
    apply Real.log_le_log (by positivity)
    nlinarith [abs_nonneg t, sq_abs t]
  have hpi : 1 < Real.log Real.pi := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  have hg := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.log_two_gt_d9
  linarith

end gamma_log_derivative
end Core
end invariant_function_structure

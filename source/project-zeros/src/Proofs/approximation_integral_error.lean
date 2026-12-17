module

public import Proofs.piecewise_integral_average
public import Proofs.harmonic_sum_bound

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds.approximation_integral_error

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem approximation_error_bound_approximation_integral_error {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_ne_zero_right : 0 < Δ) (abs_disc_ge_one : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    ∫ u in (0 : ℝ)..T, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
      8 * (1 + |γ|) * Δ * (1 + logarithmic_main_term u0 T) := by
  have h_eval_ne_zero_2 : 0 < u0 := by linarith
  have valuation_subring_integral : 0 ≤ T := le_trans (by positivity) hRT
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ u, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4 := by
    intro u
    obtain ⟨hS0, hS2⟩ := house_bound_transfer.piecewise_bounded_by_two hψ h_eval_ne_zero_2 T h_ne_zero_right R τ u
    obtain ⟨rational_in_zmultiples_implies_zero, -, hf2⟩ := house_bound_transfer.target_function_bounds hψ h_eval_ne_zero_2 T τ u
    rw [abs_le]
    constructor <;> linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun
      (continuous_abs.measurable.comp ((house_bound_transfer.auxiliary_function_measurable γ ψ u0 T Δ R τ).sub
        (house_bound_transfer.target_function_measurable γ ψ u0 T τ))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (homogeneous_poly_eval_bound_galois_valuation_analytic_structure u).trans (le_abs_self _)
  have hsplit : (∫ u in (0 : ℝ)..(R : ℝ) * Δ, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) +
      (∫ u in (R : ℝ) * Δ..T, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) =
      ∫ u in (0 : ℝ)..T, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  have h_unit_submodule_prod : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) =
      ∫ u in (0 : ℝ)..(R : ℝ) * Δ, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun u => |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R)
      (fun k _ => hint _ _)
    simpa only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] using h
  have hcell : ∀ r ∈ Finset.range R,
      (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤
        (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) := by
    intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr'
    have two_r_t_eq_rho : ((r : ℝ) + 1) * Δ ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right hrR h_ne_zero_right.le) hRT
    calc (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
        ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hle (hint _ _)
            intervalIntegrable_const (fun u hu => ?_)
          rw [house_bound_transfer.piecewise_avg_equals_integral_over_delta γ ψ u0 T h_ne_zero_right hr' τ hu.1.le hu.2]
          exact house_bound_transfer.integral_avg_approximates_target hψ hu0 h_ne_zero_right two_r_t_eq_rho τ hu.1.le hu.2.le
      _ = (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hM : 0 ≤ logarithmic_main_term u0 T := by
    simp only [logarithmic_main_term]
    exact mul_nonneg h_eval_ne_zero_2.le (Real.log_nonneg (by
      have := div_nonneg valuation_subring_integral h_eval_ne_zero_2.le
      linarith))
  have hsum : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤
      (2 + |γ|) * Δ * (Δ + logarithmic_main_term u0 T) := by
    calc ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
        ≤ ∑ r ∈ Finset.range R, (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) :=
          Finset.sum_le_sum hcell
      _ = (2 + |γ|) * Δ * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) := by
          rw [Finset.mul_sum]
      _ ≤ (2 + |γ|) * Δ * (Δ + logarithmic_main_term u0 T) := by
          have hc : 0 ≤ (2 + |γ|) * Δ := mul_nonneg (by positivity) h_ne_zero_right.le
          exact mul_le_mul_of_nonneg_left (harmonic_sum_bound h_eval_ne_zero_2 h_ne_zero_right valuation_subring_integral (by linarith)) hc
  have htail : (∫ u in (R : ℝ) * Δ..T, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤ 2 * (2 * Δ) := by
    calc (∫ u in (R : ℝ) * Δ..T, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤ ∫ u in (R : ℝ) * Δ..T, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hRT (hint _ _)
            intervalIntegrable_const (fun u hu => ?_)
          have hz : piecewise_integral_average γ ψ u0 T Δ R τ u = 0 :=
            house_bound_transfer.piecewise_zero_outside_range γ ψ u0 T Δ R τ (fun r hr h => by
              have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
              have := mul_le_mul_of_nonneg_right hrR h_ne_zero_right.le
              linarith [hu.1, h.2])
          obtain ⟨rational_in_zmultiples_implies_zero, -, hf2⟩ := house_bound_transfer.target_function_bounds hψ h_eval_ne_zero_2 T τ u
          rw [hz, zero_sub, abs_neg, abs_of_nonneg rational_in_zmultiples_implies_zero]
          exact hf2
      _ = (T - R * Δ) * 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * (2 * Δ) := by nlinarith
  rw [← hsplit, ← h_unit_submodule_prod]
  have hg := abs_nonneg γ
  have e1 : (2 + |γ|) * (Δ + logarithmic_main_term u0 T) ≤ 2 * (1 + |γ|) * (1 + logarithmic_main_term u0 T) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + |γ|) (by linarith : 0 ≤ 1 - Δ),
      mul_nonneg hg (by linarith : 0 ≤ 1 + logarithmic_main_term u0 T)]
  have e2 : (4 : ℝ) ≤ 4 * (1 + |γ|) * (1 + logarithmic_main_term u0 T) := by
    nlinarith [mul_nonneg hg hM]
  calc (∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)) +
        (∫ u in (R : ℝ) * Δ..T, |piecewise_integral_average γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
      ≤ (2 + |γ|) * Δ * (Δ + logarithmic_main_term u0 T) + 2 * (2 * Δ) := add_le_add hsum htail
    _ = Δ * ((2 + |γ|) * (Δ + logarithmic_main_term u0 T) + 4) := by ring
    _ ≤ Δ * (2 * (1 + |γ|) * (1 + logarithmic_main_term u0 T) + 4 * (1 + |γ|) * (1 + logarithmic_main_term u0 T)) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) h_ne_zero_right.le
    _ ≤ 8 * (1 + |γ|) * Δ * (1 + logarithmic_main_term u0 T) := by
        nlinarith [mul_nonneg h_ne_zero_right.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + |γ|)
          (by linarith : 0 ≤ 1 + logarithmic_main_term u0 T))]

end spectral_character_approximation.bump_function_integral_bounds.approximation_integral_error

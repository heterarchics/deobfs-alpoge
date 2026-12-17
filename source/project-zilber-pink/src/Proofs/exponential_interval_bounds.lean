module
public import Proofs.smoothed_kernel_sum
public import Proofs.step_function_exponential
public import Proofs.interval_integral_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace step_function_integral_and_exponential_bounds

variable {e : ℝ → ℝ} {h₀ β' : ℝ}

theorem half_over_twenty_times_h_leq_bound (hh : 0 < h₀) : (ceil_eta_over_h (1 / 20) h₀ : ℝ) * h₀ ≤ 1 / 20 + h₀ := by
  have h1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hh.le)
  have h2 := mul_lt_mul_of_pos_right h1 hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  unfold ceil_eta_over_h
  linarith

theorem in_unit_interval_step_function_integral_and_exponential_bounds (he : bump_function_properties_additive_combinatorics_sieve (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (j₁ j₂ : ℤ)
    (μ : ℝ) : weighted_average_with_threshold e (1 / 20) h₀ β' j₁ j₂ μ ∈ Set.Icc 0 1 := by
  unfold weighted_average_with_threshold
  split_ifs
  · exact smoothed_sum_in_unit_interval he (by norm_num) (by norm_num) hh (by linarith) _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem exponential_interval_characterization (he : bump_function_properties_additive_combinatorics_sieve (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (sieve_nonzero_cond : j₂ + ceil_eta_over_h (1 / 20) h₀ < j₃ - ceil_eta_over_h (1 / 20) h₀) {A α : ℕ}
    (hα : α < A) :
    ∃ p q : ℤ, j₂ - ceil_eta_over_h (1 / 20) h₀ ≤ p ∧ p ≤ j₂ + ceil_eta_over_h (1 / 20) h₀ ∧
      j₃ - ceil_eta_over_h (1 / 20) h₀ ≤ q ∧ q ≤ j₃ + ceil_eta_over_h (1 / 20) h₀ ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * weighted_average_with_threshold e (1 / 20) h₀ β' j₂ j₃ μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀)) := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hα)
  have h_infimum : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := level_set_characterization_of_monotone_antitone_step_function (F := normalized_partial_sum e (1 / 20) h₀ j₂ j₃)
    (lo := j₂ - ceil_eta_over_h (1 / 20) h₀) (b := j₂ + ceil_eta_over_h (1 / 20) h₀)
    (c := j₃ - ceil_eta_over_h (1 / 20) h₀) (hi := j₃ + ceil_eta_over_h (1 / 20) h₀) sieve_nonzero_cond (by omega)
    (fun t ht => smoothed_sum_vanishes_far he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t ht => smoothed_sum_vanishes_far he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t main_hypothesis_bundle_instance height_of_pair_u_one => smoothed_sum_equals_one_near he (by norm_num) (by norm_num) hh h_infimum (Set.mem_Ico.2 ⟨main_hypothesis_bundle_instance, height_of_pair_u_one⟩))
    (smoothed_sum_monotone_on_left he (by norm_num) (by norm_num) hh j₂ j₃)
    (smoothed_sum_antitone_on_right he (by norm_num) (by norm_num) hh j₂ j₃)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast hα)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hμ => ?_⟩
  rw [weighted_average_with_threshold, if_pos hμ, ← floor_log_exp_ineq hβ' hh hμ p, ← floor_log_lt_iff_lt_exp hβ' hh hμ q, ← h5,
    div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

theorem mu_in_j2_or_j3_exponential_interval (he : bump_function_properties_additive_combinatorics_sieve (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    (j₂ j₃ : ℤ) {μ : ℝ} (hμ : 0 < μ) (h0 : 0 < weighted_average_with_threshold e (1 / 20) h₀ β' j₂ j₃ μ)
    (h1 : weighted_average_with_threshold e (1 / 20) h₀ β' j₂ j₃ μ < 1) :
    (β' * Real.exp (((j₂ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₂ + ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₃ + ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
  have h_infimum : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [weighted_average_with_threshold, if_pos hμ] at h0 h1
  rw [← floor_log_exp_ineq hβ' hh hμ, ← floor_log_lt_iff_lt_exp hβ' hh hμ, ← floor_log_exp_ineq hβ' hh hμ,
    ← floor_log_lt_iff_lt_exp hβ' hh hμ]
  set t := ⌊Real.log (μ / β') / h₀⌋
  by_cases ha : t < j₂ - ceil_eta_over_h (1 / 20) h₀ ∨ j₃ + ceil_eta_over_h (1 / 20) h₀ ≤ t
  · exfalso
    have := smoothed_sum_vanishes_far he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃) (t := t)
      (fun hm => by rw [Set.mem_Ico] at hm; omega)
    linarith
  · by_cases hb : j₂ + ceil_eta_over_h (1 / 20) h₀ ≤ t ∧ t < j₃ - ceil_eta_over_h (1 / 20) h₀
    · exfalso
      have := smoothed_sum_equals_one_near he (by norm_num) (by norm_num) hh h_infimum (Set.mem_Ico.2 hb)
      linarith
    · omega

theorem mu_upper_bound_j3_exponential (he : bump_function_properties_additive_combinatorics_sieve (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ j₃ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < weighted_average_with_threshold e (1 / 20) h₀ β' j₂ j₃ μ) :
    μ < β' * Real.exp (((j₃ + ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by
  rw [weighted_average_with_threshold, if_pos hμ] at h0
  rw [← floor_log_lt_iff_lt_exp hβ' hh hμ]
  by_contra hc
  push Not at hc
  have := smoothed_sum_vanishes_far he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃)
    (t := ⌊Real.log (μ / β') / h₀⌋) (fun hm => by rw [Set.mem_Ico] at hm; omega)
  linarith

theorem complement_identity_step_function_integral_and_exponential_bounds (he : bump_function_properties_additive_combinatorics_sieve (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hj₂ : 0 ≤ j₂) (hj₂₃ : j₂ ≤ j₃) {μ : ℝ} (hμ : 0 < μ)
    (hlo : β' * Real.exp (((ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ)
    (hhi : μ < β' * Real.exp (((j₃ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀)) :
    weighted_average_with_threshold e (1 / 20) h₀ β' 0 j₂ μ = 1 - weighted_average_with_threshold e (1 / 20) h₀ β' j₂ j₃ μ := by
  have h_infimum : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [← floor_log_exp_ineq hβ' hh hμ] at hlo
  rw [← floor_log_lt_iff_lt_exp hβ' hh hμ] at hhi
  rw [weighted_average_with_threshold, weighted_average_with_threshold, if_pos hμ, if_pos hμ]
  have bound_add_diophantine_approximation_bounds_7 := smoothed_sum_additivity (e := e) (η := 1 / 20) (h := h₀) hj₂ hj₂₃ ⌊Real.log (μ / β') / h₀⌋
  rw [smoothed_sum_equals_one_near he (by norm_num) (by norm_num) hh h_infimum (j₁ := 0) (j₂ := j₃)
    (Set.mem_Ico.2 ⟨by omega, by omega⟩)] at bound_add_diophantine_approximation_bounds_7
  linarith

theorem zero_above_exponential (he : bump_function_properties_additive_combinatorics_sieve (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (hhi : β' * Real.exp (((j₂ + ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ) :
    weighted_average_with_threshold e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  rw [← floor_log_exp_ineq hβ' hh hμ] at hhi
  rw [weighted_average_with_threshold, if_pos hμ]
  exact smoothed_sum_vanishes_far he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)

theorem zero_below_negative_exponential (he : bump_function_properties_additive_combinatorics_sieve (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hlo : μ < β' * Real.exp (((-(ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀)) :
    weighted_average_with_threshold e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  unfold weighted_average_with_threshold
  split_ifs with hμ
  · rw [← floor_log_lt_iff_lt_exp hβ' hh hμ] at hlo
    exact smoothed_sum_vanishes_far he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)
  · rfl

end step_function_integral_and_exponential_bounds
end additive_combinatorics_sieve

module
public import Proofs.smoothed_kernel_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.galois_valuation_construction

private theorem floor_log_exp_sandwich {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) :
    β * Real.exp ((⌊Real.log (μ / β) / h⌋ : ℝ) * h) ≤ μ ∧
      μ < β * Real.exp (((⌊Real.log (μ / β) / h⌋ : ℝ) + 1) * h) := by
  set t := ⌊Real.log (μ / β) / h⌋
  have h1 : (t : ℝ) ≤ Real.log (μ / β) / h := Int.floor_le _
  have h2 : Real.log (μ / β) / h < (t : ℝ) + 1 := Int.lt_floor_add_one _
  have hμβ : 0 < μ / β := div_pos hμ hβ
  constructor
  · have h3 : (t : ℝ) * h ≤ Real.log (μ / β) := by rwa [le_div_iff₀ hh] at h1
    have h4 := Real.exp_le_exp.mpr h3
    rw [Real.exp_log hμβ, le_div_iff₀ hβ] at h4
    linarith [mul_comm β (Real.exp ((t : ℝ) * h))]
  · have h3 : Real.log (μ / β) < ((t : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at h2
    have h4 := Real.exp_lt_exp.mpr h3
    rw [Real.exp_log hμβ, div_lt_iff₀ hβ] at h4
    linarith [mul_comm β (Real.exp (((t : ℝ) + 1) * h))]

private theorem ceil_div_bound {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    η ≤ (ceil_eta_over_h η h : ℝ) * h ∧ (ceil_eta_over_h η h : ℝ) * h ≤ η + h := by
  have h1 : η / h ≤ (ceil_eta_over_h η h : ℝ) := Nat.le_ceil _
  have h2 : (ceil_eta_over_h η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · rwa [div_le_iff₀ hh] at h1
  · have h3 : (ceil_eta_over_h η h : ℝ) * h < (η / h + 1) * h := mul_lt_mul_of_pos_right h2 hh
    have h4 : (η / h + 1) * h = η + h := by field_simp
    linarith

private theorem exp_neg_linear_bound {η : ℝ} (hη : 0 < η) (eta_bound : η ≤ 1 / 5) : Real.exp (-η) ≤ 1 - η / 4 := by
  have hpos := Real.exp_pos (-η)
  have exp_nilpotent_intertiner : Real.exp (-η) * (1 + η) ≤ 1 := by
    calc Real.exp (-η) * (1 + η) ≤ Real.exp (-η) * Real.exp η := by
          gcongr; linarith [Real.add_one_le_exp η]
      _ = 1 := by rw [← Real.exp_add]; simp
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have h1 : (1 - η / 4) * (1 + η) < Real.exp (-η) * (1 + η) := mul_lt_mul_of_pos_right kernel_nonzero (by linarith)
  nlinarith

private theorem e_vanishes_far_from_center {e : ℝ → ℝ} {η h β μ : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : (ceil_eta_over_h η h : ℤ) < |⌊Real.log (μ / β) / h⌋ - j|) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  obtain ⟨hlo, hhi⟩ := floor_log_exp_sandwich hβ hh hμ
  set t := ⌊Real.log (μ / β) / h⌋
  by_contra kernel_nonzero
  have hx := he.supp _ kernel_nonzero
  rw [Set.mem_Ioo] at hx
  have hE : 0 < β * Real.exp ((j : ℝ) * h) := by positivity
  obtain ⟨hρ, -⟩ := ceil_div_bound hη hh
  have beta_sc_le_lo : Real.exp (((t : ℝ) - j) * h) ≤ μ / (β * Real.exp ((j : ℝ) * h)) := by
    rw [le_div_iff₀ hE]
    calc Real.exp (((t : ℝ) - j) * h) * (β * Real.exp ((j : ℝ) * h))
        = β * Real.exp (((t : ℝ) - j) * h + (j : ℝ) * h) := by rw [Real.exp_add]; ring
      _ = β * Real.exp ((t : ℝ) * h) := by rw [show ((t : ℝ) - j) * h + (j : ℝ) * h = (t : ℝ) * h by ring]
      _ ≤ μ := hlo
  have h_exp_inequality : μ / (β * Real.exp ((j : ℝ) * h)) < Real.exp (((t : ℝ) - j + 1) * h) := by
    rw [div_lt_iff₀ hE]
    calc μ < β * Real.exp (((t : ℝ) + 1) * h) := hhi
      _ = β * Real.exp (((t : ℝ) - j + 1) * h + (j : ℝ) * h) := by
          rw [show ((t : ℝ) - j + 1) * h + (j : ℝ) * h = ((t : ℝ) + 1) * h by ring]
      _ = Real.exp (((t : ℝ) - j + 1) * h) * (β * Real.exp ((j : ℝ) * h)) := by rw [Real.exp_add]; ring
  rcases lt_abs.mp hj with h1 | h1
  · have h2 : (ceil_eta_over_h η h : ℤ) + 1 ≤ t - j := h1
    have h3 : (ceil_eta_over_h η h : ℝ) + 1 ≤ (t : ℝ) - j := by exact_mod_cast h2
    have h4 : ((ceil_eta_over_h η h : ℝ) + 1) * h ≤ ((t : ℝ) - j) * h := mul_le_mul_of_nonneg_right h3 hh.le
    have h5 := Real.add_one_le_exp (((t : ℝ) - j) * h)
    nlinarith
  · have h2 : t - j + 1 ≤ -(ceil_eta_over_h η h : ℤ) := by omega
    have h3 : (t : ℝ) - j + 1 ≤ -(ceil_eta_over_h η h : ℝ) := by exact_mod_cast h2
    have h4 : ((t : ℝ) - j + 1) * h ≤ -(ceil_eta_over_h η h : ℝ) * h := mul_le_mul_of_nonneg_right h3 hh.le
    have h5 : Real.exp (((t : ℝ) - j + 1) * h) ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    have reduction_coordinate_height_dichotomy := exp_neg_linear_bound hη eta_bound
    linarith

private theorem e_minus_correction_outside_range {e : ℝ → ℝ} {η h β μ : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : j ∉ Finset.Icc (⌊Real.log (μ / β) / h⌋ - ceil_eta_over_h η h) (⌊Real.log (μ / β) / h⌋ + ceil_eta_over_h η h)) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) - eval_at_exp_scale e h (⌊Real.log (μ / β) / h⌋ - j) = 0 := by
  have h_integrable_10 : (ceil_eta_over_h η h : ℤ) < |⌊Real.log (μ / β) / h⌋ - j| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rw [lt_abs]
    omega
  rw [e_vanishes_far_from_center he hη eta_bound hh hβ hμ h_integrable_10, coefficient_vanishes_large_r he hη eta_bound hh h_integrable_10, sub_zero]

private theorem partial_sum_ratio_identity {e : ℝ → ℝ} {η h β μ : ℝ} (hμ : 0 < μ) (j₁ j₂ : ℤ) :
    weighted_average_with_threshold e η h β j₁ j₂ μ =
      (∑ j ∈ Finset.Ico j₁ j₂, eval_at_exp_scale e h (⌊Real.log (μ / β) / h⌋ - j)) / geometric_sum e η h := by
  simp only [weighted_average_with_threshold, hμ, ↓reduceIte, normalized_partial_sum]

private theorem e_vanishes_nonpositive_mu {e : ℝ → ℝ} {η h β μ : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (eta_bound : η ≤ 1 / 5)
    (hβ : 0 < β) (hμ : μ ≤ 0) (j : ℤ) : e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  by_contra kernel_nonzero
  have h1 := (he.supp _ kernel_nonzero).1
  have h2 : μ / (β * Real.exp ((j : ℝ) * h)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ (by positivity)
  linarith

private theorem sum_residual_bound {e : ℝ → ℝ} {η h β μ : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (hμ : 0 < μ) (j₁ j₂ : ℤ) :
    |∑ j ∈ Finset.Ico j₁ j₂,
        (e (μ / (β * Real.exp ((j : ℝ) * h))) - eval_at_exp_scale e h (⌊Real.log (μ / β) / h⌋ - j))| ≤
      (2 * (ceil_eta_over_h η h : ℝ) + 1) * (5 * h / η) := by
  obtain ⟨hlo, hhi⟩ := floor_log_exp_sandwich hβ hh hμ
  set t := ⌊Real.log (μ / β) / h⌋ with ht
  set ρ := ceil_eta_over_h η h with hρ
  set D : ℤ → ℝ := fun j => e (μ / (β * Real.exp ((j : ℝ) * h))) - eval_at_exp_scale e h (t - j) with hD
  have hsub : ∑ j ∈ Finset.Ico j₁ j₂, D j =
      ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), D j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · exact e_minus_correction_outside_range he hη eta_bound hh hβ hμ hj
  have hmem : μ ∈ Set.Icc (β * Real.exp ((t : ℝ) * h)) (β * Real.exp (((t : ℝ) + 1) * h)) := ⟨hlo, hhi.le⟩
  have hcard : ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card ≤ 2 * ρ + 1 := by
    calc ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card
        ≤ (Finset.Icc (t - ρ) (t + ρ)).card := Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2
      _ = 2 * ρ + 1 := by rw [Int.card_Icc]; omega
  change |∑ j ∈ Finset.Ico j₁ j₂, D j| ≤ _
  rw [hsub]
  calc |∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), D j|
      ≤ ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), |D j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), 5 * h / η :=
        Finset.sum_le_sum fun j _ => exp_scaled_approximation_error_bound he hη eta_bound hh hh' hβ hmem
    _ = ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card * (5 * h / η) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (ρ : ℝ) + 1) * (5 * h / η) := by
        gcongr
        exact_mod_cast hcard

theorem normalized_sum_approximation_bound {e : ℝ → ℝ} {η h β : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ) :
    |∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / geometric_sum e η h - weighted_average_with_threshold e η h β j₁ j₂ μ| ≤
      550 * h / η := by
  have hS0 : η / (50 * h) ≤ geometric_sum e η h := normalizing_factor_lower_bound he hη eta_bound hh hh'
  have h_u_pos : 0 < geometric_sum e η h := lt_of_lt_of_le (by positivity) hS0
  rcases le_or_gt μ 0 with hμ | hμ
  · have hm : weighted_average_with_threshold e η h β j₁ j₂ μ = 0 := by simp [weighted_average_with_threshold, not_lt.mpr hμ]
    simp only [e_vanishes_nonpositive_mu he eta_bound hβ hμ,         zero_div, Finset.sum_const_zero, hm, sub_zero, abs_zero]
    positivity
  · rw [partial_sum_ratio_identity hμ, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos h_u_pos]
    have key := sum_residual_bound he hη eta_bound hh hh' hβ hμ j₁ j₂
    obtain ⟨-, h_main_hyp⟩ := ceil_div_bound hη hh
    have h_pow_le_4 : h * 15 ≤ η := by nlinarith
    have hnum : 0 ≤ (2 * (ceil_eta_over_h η h : ℝ) + 1) * (5 * h / η) := by positivity
    calc _ ≤ (2 * (ceil_eta_over_h η h : ℝ) + 1) * (5 * h / η) / geometric_sum e η h := by gcongr
      _ ≤ (2 * (ceil_eta_over_h η h : ℝ) + 1) * (5 * h / η) / (η / (50 * h)) :=
          div_le_div_of_nonneg_left hnum (by positivity) hS0
      _ ≤ 550 * h / η := by
          rw [div_le_iff₀ (by positivity)]
          have e1 : 550 * h / η * (η / (50 * h)) = 11 := by field_simp; ring
          have e2 : (2 * (ceil_eta_over_h η h : ℝ) + 1) * (5 * h / η) = 5 * (2 * ((ceil_eta_over_h η h : ℝ) * h) + h) / η := by
            field_simp
          rw [e1, e2, div_le_iff₀ hη]
          nlinarith

theorem mu_in_interval_if_sum_differs {e : ℝ → ℝ} {η h β : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ)
    (kernel_nonzero : ∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / geometric_sum e η h ≠ weighted_average_with_threshold e η h β j₁ j₂ μ) :
    μ ∈ Set.Icc (β * Real.exp (((j₁ : ℝ) - ceil_eta_over_h η h) * h)) (β * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · exfalso
    apply kernel_nonzero
    have hm : weighted_average_with_threshold e η h β j₁ j₂ μ = 0 := by simp [weighted_average_with_threshold, not_lt.mpr hμ]
    simp only [e_vanishes_nonpositive_mu he eta_bound hβ hμ, zero_div, Finset.sum_const_zero, hm]
  · obtain ⟨hlo, hhi⟩ := floor_log_exp_sandwich hβ hh hμ
    rw [partial_sum_ratio_identity hμ, ← Finset.sum_div] at kernel_nonzero
    have hD : ∑ j ∈ Finset.Ico j₁ j₂,
        (e (μ / (β * Real.exp ((j : ℝ) * h))) - eval_at_exp_scale e h (⌊Real.log (μ / β) / h⌋ - j)) ≠ 0 := by
      intro h0
      apply kernel_nonzero
      rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
      rw [h0]
    obtain ⟨j, hj, h_deriv_bound_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
    have radical_mem : j ∈ Finset.Icc (⌊Real.log (μ / β) / h⌋ - ceil_eta_over_h η h) (⌊Real.log (μ / β) / h⌋ + ceil_eta_over_h η h) := by
      by_contra hnot
      exact h_deriv_bound_2 (e_minus_correction_outside_range he hη eta_bound hh hβ hμ hnot)
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc] at radical_mem
    set t := ⌊Real.log (μ / β) / h⌋
    have h1 : (j₁ : ℝ) - ceil_eta_over_h η h ≤ (t : ℝ) := by
      have h3 : j₁ - (ceil_eta_over_h η h : ℤ) ≤ t := by omega
      exact_mod_cast h3
    have h2 : (t : ℝ) + 1 ≤ (j₂ : ℝ) + ceil_eta_over_h η h := by
      have h3 : t + 1 ≤ j₂ + (ceil_eta_over_h η h : ℤ) := by omega
      exact_mod_cast h3
    constructor
    · calc β * Real.exp (((j₁ : ℝ) - ceil_eta_over_h η h) * h) ≤ β * Real.exp ((t : ℝ) * h) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hh.le)) hβ.le
        _ ≤ μ := hlo
    · calc μ ≤ β * Real.exp (((t : ℝ) + 1) * h) := hhi.le
        _ ≤ β * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hh.le)) hβ.le

end additive_combinatorics_sieve.galois_valuation_construction

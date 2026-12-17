module
public import Proofs.bump_function_sums

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace geometric_sum_coefficient_bounds

variable {e : ℝ → ℝ} {η h : ℝ}

theorem coefficient_vanishes_large_r (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (ceil_eta_over_h η h : ℤ) < |r|) : eval_at_exp_scale e h r = 0 := by
  by_contra kernel_nonzero_2
  have hs := he.supp _ kernel_nonzero_2
  have hρ : η / h ≤ (ceil_eta_over_h η h : ℝ) := Nat.le_ceil _
  have hr' : (ceil_eta_over_h η h : ℝ) < |(r : ℝ)| := by exact_mod_cast hr
  have r_exists : η < |(r : ℝ)| * h := by
    have := lt_of_le_of_lt hρ hr'
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at r_exists
    have := Real.add_one_le_exp ((r : ℝ) * h)
    have := hs.2
    linarith
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at r_exists
    have h1 : Real.exp ((r : ℝ) * h) < Real.exp (-η) := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-η) ≤ 1 / (1 + η) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp η])
    have h3 : 1 / (1 + η) ≤ 1 - η / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := hs.1
    linarith

theorem quantity_lower_bound_one_eighth (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) : 1 / 8 ≤ geometric_sum e η h := by
  unfold geometric_sum
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(ceil_eta_over_h η h : ℤ)) (ceil_eta_over_h η h) := by
    simp
  have hle := Finset.single_le_sum (f := fun r => eval_at_exp_scale e h r) (fun r _ => he.nonneg _) h0
  have h1 : eval_at_exp_scale e h 0 = e 1 := by simp [eval_at_exp_scale]
  have h2 : 1 / 8 ≤ e 1 := he.low 1 (by constructor <;> linarith)
  linarith

theorem quantity_positive (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) : 0 < geometric_sum e η h := by
  linarith [quantity_lower_bound_one_eighth (h := h) he hη]

theorem coefficient_vanishes_outside_range (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) {t j : ℤ}
    (hj : j ∉ Finset.Icc (t - ceil_eta_over_h η h) (t + ceil_eta_over_h η h)) : eval_at_exp_scale e h (t - j) = 0 := by
  apply coefficient_vanishes_large_r he hη eta_bound hh
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rw [lt_abs]
  omega

theorem pair_quantity_nonnegative (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ normalized_partial_sum e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) (quantity_positive he hη).le

theorem pair_quantity_vanishes_far_apart (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - ceil_eta_over_h η h ∨ j₂ + ceil_eta_over_h η h ≤ t) : normalized_partial_sum e η h j₁ j₂ t = 0 := by
  unfold normalized_partial_sum
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  apply coefficient_vanishes_outside_range he hη eta_bound hh
  simp only [Finset.mem_Ico] at hj
  simp only [Finset.mem_Icc, not_and, not_le]
  omega

theorem pair_quantity_additive {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    normalized_partial_sum e η h j₁ j₂ t + normalized_partial_sum e η h j₂ j₃ t = normalized_partial_sum e η h j₁ j₃ t := by
  unfold normalized_partial_sum
  rw [← add_div, ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃)]

end geometric_sum_coefficient_bounds
end additive_combinatorics_sieve

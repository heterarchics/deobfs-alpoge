module
public import Proofs.bump_function_sums
public import Proofs.geometric_sum_exp_bounds

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve

variable {e : ℝ → ℝ} {η h : ℝ}

namespace smoothed_kernel_sum_identities

theorem exp_neg_eta_lt_one_minus_eta_over_four (hη : 0 < η) (eta_bound : η ≤ 1 / 5) : Real.exp (-η) < 1 - η / 4 := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-η) := Real.exp_pos _
  nlinarith

end smoothed_kernel_sum_identities

open smoothed_kernel_sum_identities

theorem coefficient_vanishes_large_r (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (ceil_eta_over_h η h : ℤ) < |r|) : eval_at_exp_scale e h r = 0 := by
  by_contra kernel_nonzero
  have hs := he.supp _ kernel_nonzero
  have hρ : η / h ≤ (ceil_eta_over_h η h : ℝ) := Nat.le_ceil _
  have h1 : ((ceil_eta_over_h η h : ℤ) : ℝ) + 1 ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (show (ceil_eta_over_h η h : ℤ) + 1 ≤ |r| by omega)
  have h2 : η < |(r : ℝ)| * h := by
    have : η / h < |(r : ℝ)| := by push_cast at h1; linarith
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h2
    have h3 : Real.exp η < Real.exp (r * h) := Real.exp_lt_exp.mpr h2
    have h4 : η + 1 ≤ Real.exp η := Real.add_one_le_exp η
    linarith [hs.2]
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h2
    have h3 : Real.exp (r * h) < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hs.1, exp_neg_eta_lt_one_minus_eta_over_four       hη eta_bound]

namespace smoothed_kernel_sum_identities

theorem kernel_sum_index_shift (j₁ j₂ t : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, eval_at_exp_scale e h (t - j) = ∑ r ∈ Finset.Ioc (t - j₂) (t - j₁), eval_at_exp_scale e h r := by
  apply Finset.sum_nbij' (fun j => t - j) (fun r => t - r)
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega
  · intro j _; ring
  · intro r _; ring
  · intro j _; rfl

theorem kernel_sum_support_filter (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) (s : Finset ℤ) :
    ∑ r ∈ s, eval_at_exp_scale e h r =
      ∑ r ∈ s.filter (fun r => -(ceil_eta_over_h η h : ℤ) ≤ r ∧ r ≤ ceil_eta_over_h η h), eval_at_exp_scale e h r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · exact coefficient_vanishes_large_r he hη eta_bound hh (by rw [lt_abs]; omega)

theorem smoothed_sum_formula (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    normalized_partial_sum e η h j₁ j₂ t = (∑ r ∈ (Finset.Ioc (t - j₂) (t - j₁)).filter
      (fun r => -(ceil_eta_over_h η h : ℤ) ≤ r ∧ r ≤ ceil_eta_over_h η h), eval_at_exp_scale e h r) / geometric_sum e η h := by
  rw [normalized_partial_sum, kernel_sum_index_shift, kernel_sum_support_filter he hη eta_bound hh]

theorem normalizing_factor_nonneg (he : bump_function_properties_additive_combinatorics_sieve η e) : 0 ≤ geometric_sum e η h :=
  Finset.sum_nonneg fun _ _ => he.nonneg _

end smoothed_kernel_sum_identities

theorem normalizing_factor_lower_bound (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ geometric_sum e η h := by
  set M := ⌊η / (9 * h)⌋₊ with hM
  have hX : 500 ≤ η / h := by rw [le_div_iff₀ hh]; nlinarith
  have h_sub_ne_zero : η / (9 * h) = η / h / 9 := by field_simp
  have place_log_norm_bound : (M : ℝ) * h ≤ η / 9 := by
    have := Nat.floor_le (show 0 ≤ η / (9 * h) by positivity)
    rw [← hM] at this
    calc (M : ℝ) * h ≤ η / (9 * h) * h := by gcongr
      _ = η / 9 := by field_simp
  have m_plus_one_le_exp : η / h / 9 < (M : ℝ) + 1 := by rw [← h_sub_ne_zero, hM]; exact Nat.lt_floor_add_one _
  have h_bound_74 : M ≤ ceil_eta_over_h η h := by
    refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
    exact div_le_div_of_nonneg_left hη.le hh (by linarith)
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(ceil_eta_over_h η h : ℤ)) (ceil_eta_over_h η h) := by
    intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  have diag_conjugator_low_eigenvalue : ∀ r ∈ Finset.Icc (-(M : ℤ)) M, (1 / 8 : ℝ) ≤ eval_at_exp_scale e h r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ)| ≤ M := by
      rw [abs_le]; constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ r from hr.1); exact_mod_cast hr.2]
    have r_exists : |(r : ℝ) * h| ≤ η / 9 := by
      rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right hr' hh.le).trans place_log_norm_bound
    rw [abs_le] at r_exists
    apply he.low
    constructor
    · linarith [Real.add_one_le_exp ((r : ℝ) * h)]
    · have h1 : Real.exp ((r : ℝ) * h) ≤ Real.exp (η / 9) := Real.exp_le_exp.mpr r_exists.2
      have h2 : Real.exp (η / 9) < 1 / (1 - η / 9) :=
        Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
      have h3 : 1 / (1 - η / 9) ≤ 1 + η / 8 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  calc η / (50 * h) = η / h / 50 := by field_simp
    _ ≤ (2 * M + 1) * (1 / 8) := by nlinarith
    _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * (1 / 8) := by rw [hcard]
    _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, eval_at_exp_scale e h r := by
        rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ diag_conjugator_low_eigenvalue
    _ ≤ geometric_sum e η h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he.nonneg _

theorem smoothed_sum_additivity {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    normalized_partial_sum e η h j₁ j₂ t + normalized_partial_sum e η h j₂ j₃ t = normalized_partial_sum e η h j₁ j₃ t := by
  rw [normalized_partial_sum, normalized_partial_sum, normalized_partial_sum, ← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃),
    Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃]

theorem smoothed_sum_in_unit_interval (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : normalized_partial_sum e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS : 0 < geometric_sum e η h := lt_of_lt_of_le (by positivity) (normalizing_factor_lower_bound he hη eta_bound hh hh')
  rw [smoothed_sum_formula he hη eta_bound hh]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS.le
  · rw [div_le_one hS, geometric_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢; omega
    · intro _ _ _; exact he.nonneg _

theorem smoothed_sum_vanishes_far (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - ceil_eta_over_h η h) (j₂ + ceil_eta_over_h η h)) : normalized_partial_sum e η h j₁ j₂ t = 0 := by
  rw [smoothed_sum_formula he hη eta_bound hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(ceil_eta_over_h η h : ℤ) ≤ r ∧ r ≤ ceil_eta_over_h η h) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [this, Finset.sum_empty, zero_div]

theorem smoothed_sum_equals_one_near (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + ceil_eta_over_h η h) (j₂ - ceil_eta_over_h η h)) :
    normalized_partial_sum e η h j₁ j₂ t = 1 := by
  have hS : 0 < geometric_sum e η h := lt_of_lt_of_le (by positivity) (normalizing_factor_lower_bound he hη eta_bound hh hh')
  rw [smoothed_sum_formula he hη eta_bound hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(ceil_eta_over_h η h : ℤ) ≤ r ∧ r ≤ ceil_eta_over_h η h) =
      Finset.Icc (-(ceil_eta_over_h η h : ℤ)) (ceil_eta_over_h η h) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this]
  exact div_self hS.ne'

theorem smoothed_sum_monotone_on_left (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (normalized_partial_sum e η h j₁ j₂) (Set.Iic (j₂ - ceil_eta_over_h η h - 1)) := by
  intro t _ t' ht' htt'
  simp only [Set.mem_Iic] at ht'
  rw [smoothed_sum_formula he hη eta_bound hh, smoothed_sum_formula he hη eta_bound hh]
  apply div_le_div_of_nonneg_right _ (normalizing_factor_nonneg he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem smoothed_sum_antitone_on_right (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (normalized_partial_sum e η h j₁ j₂) (Set.Ici (j₁ + ceil_eta_over_h η h)) := by
  intro t ht t' _ htt'
  simp only [Set.mem_Ici] at ht
  rw [smoothed_sum_formula he hη eta_bound hh, smoothed_sum_formula he hη eta_bound hh]
  apply div_le_div_of_nonneg_right _ (normalizing_factor_nonneg he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem exp_scaled_approximation_error_bound (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - eval_at_exp_scale e h (t - j)| ≤ 5 * h / η :=
  geometric_sum_approximation.e_approximation_error_bound he hη eta_bound hh hh' hβ hμ

theorem weighted_sum_integral_upper_bound (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / geometric_sum e η h ≤
      (∫ μ, weighted_average_with_threshold e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + ceil_eta_over_h η h) * h)) * h / η ^ 2 :=
  geometric_sum_approximation.sum_integral_upper_bound he hη eta_bound hh hh' hβ j₁ j₂

theorem geometric_sum_upper_bound_additive_combinatorics_sieve (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / geometric_sum e η h ≤
      100 * (β * Real.exp ((j₂ + ceil_eta_over_h η h) * h)) / η :=
  geometric_sum_approximation.geometric_sum_upper_bound_geometric_sum_approximation he hη eta_bound hh hh' hβ j₁ j₂

end additive_combinatorics_sieve

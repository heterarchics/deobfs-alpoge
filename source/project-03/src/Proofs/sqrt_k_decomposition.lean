module
public import Proofs.house_bound_height_spectrum

public section

noncomputable section

namespace valuation_height_bounds_3

open Complex

private lemma real_part_from_normSq {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) : u.re = ((1 + q₁ - q₂) / 2 : ℚ) := by
  rw [normSq_apply] at h₁ h₂
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h₂
  push_cast
  linarith

private lemma imag_part_sq_from_normSq {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) :
    u.im ^ 2 = ((q₁ - ((1 + q₁ - q₂) / 2) ^ 2 : ℚ) : ℝ) := by
  have hasFDeriv_re_of_hasDerivAt := real_part_from_normSq h₁ h₂
  rw [normSq_apply] at h₁
  push_cast at hasFDeriv_re_of_hasDerivAt ⊢
  linear_combination h₁ - (u.re + (1 + q₁ - q₂) / 2) * hasFDeriv_re_of_hasDerivAt

private lemma set_member_rational_combination {T : Set ℂ}
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∃ q : ℚ, normSq (u - v) = q) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    {w₀ : ℂ} (hw₀ : w₀ ∈ T) (hasFDeriv_im_of_hasDerivAt : w₀.im ≠ 0) {u : ℂ} (hu : u ∈ T) :
    ∃ s t : ℚ, u = s + t * (w₀.im * I) := by
  obtain ⟨q₁, hq₁⟩ := hT u hu 0 h0
  obtain ⟨q₂, hq₂⟩ := hT u hu 1 h1
  obtain ⟨q₃, hq3_2⟩ := hT w₀ hw₀ 0 h0
  obtain ⟨nonvanishing_coeff, pair_component⟩ := hT w₀ hw₀ 1 h1
  obtain ⟨h_decomp_10, h_second_3⟩ := hT u hu w₀ hw₀
  rw [sub_zero] at hq₁ hq3_2
  have real_part_from_norm := real_part_from_normSq hq₁ hq₂
  have real_part_bound := real_part_from_normSq hq3_2 pair_component
  have hsq := imag_part_sq_from_normSq hq3_2 pair_component
  set s : ℚ := (1 + q₁ - q₂) / 2
  set s₀ : ℚ := (1 + q₃ - nonvanishing_coeff) / 2
  have H_product_rule : (((q₁ + q₃ - h_decomp_10) / 2 - s * s₀ : ℚ) : ℝ) = u.im * w₀.im := by
    rw [normSq_apply] at hq₁ hq3_2 h_second_3
    simp only [sub_re, sub_im] at h_second_3
    push_cast
    rw [← real_part_from_norm, ← real_part_bound]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((q₁ + q₃ - h_decomp_10) / 2 - s * s₀) / (q₃ - s₀ ^ 2) :=
    ⟨_, rfl⟩
  have ht' : (t : ℝ) * w₀.im = u.im := by
    rw [ht, Rat.cast_div, ← hsq, H_product_rule]
    field_simp
  refine ⟨s, t, Complex.ext ?_ ?_⟩
  · simp [real_part_from_norm]
  · simpa using ht'.symm

theorem sqrt_k_decomposition_exists_valuation_height_bounds_5_3 : sqrt_k_decomposition_exists_valuation_height_bounds_5_2 := by
  rintro S hS h0 h1 ⟨w, hw, hasFDeriv_im_of_hasDerivAt⟩
  have hT : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, normSq (u - v) = q := by
    intro u hu v boolean_component_weight
    obtain ⟨t, ht⟩ := hS u hu v boolean_component_weight
    exact ⟨t ^ 2, by rw [normSq_eq_norm_sq, ht]; push_cast; rfl⟩
  obtain ⟨q₃, hq3_2⟩ := hT w hw 0 h0
  obtain ⟨nonvanishing_coeff, pair_component⟩ := hT w hw 1 h1
  rw [sub_zero] at hq3_2
  set k : ℚ := q₃ - ((1 + q₃ - nonvanishing_coeff) / 2) ^ 2
  have hsq : w.im ^ 2 = k := imag_part_sq_from_normSq hq3_2 pair_component
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hsq ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hasFDeriv_im_of_hasDerivAt).symm
    exact_mod_cast this
  have habs : |w.im| = √k := by rw [← Real.sqrt_sq_eq_abs, hsq]
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, w.im = ε * √k := by
    rcases abs_choice w.im with h | h
    · exact ⟨1, by rw [← habs, h]; simp⟩
    · exact ⟨-1, by rw [← habs, h]; simp⟩
  refine ⟨k, hk, fun z hz ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := set_member_rational_combination hT h0 h1 hw hasFDeriv_im_of_hasDerivAt hz
  exact ⟨s, t * ε, by rw [hst, hε]; push_cast; ring⟩

end valuation_height_bounds_3

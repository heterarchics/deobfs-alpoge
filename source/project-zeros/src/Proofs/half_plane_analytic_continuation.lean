module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace additive_combinatorics_sieve

open Complex Filter Topology Set

theorem half_plane_is_open_additive_combinatorics_sieve (a : ℝ) : IsOpen {w : ℂ | a < w.re} :=
  isOpen_lt continuous_const continuous_re

theorem analytic_continuation_half_plane_additive_combinatorics_sieve {f g : ℂ → ℂ} {a : ℝ} (ha : a < 1)
    (hf : DifferentiableOn ℂ f {w : ℂ | a < w.re}) (hg : DifferentiableOn ℂ g {w : ℂ | a < w.re})
    (hfg : ∀ w : ℂ, 1 < w.re → f w = g w) : EqOn f g {w : ℂ | a < w.re} := by
  have h2 : (2 : ℂ) ∈ {w : ℂ | a < w.re} := by
    simp only [mem_ofPred_eq, re_ofNat]
    linarith
  refine (hf.analyticOnNhd (half_plane_is_open_additive_combinatorics_sieve a)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (half_plane_is_open_additive_combinatorics_sieve a)) (convex_halfSpace_re_gt a).isPreconnected h2 ?_
  filter_upwards [(half_plane_is_open_additive_combinatorics_sieve 1).mem_nhds (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})]
    with w hw using hfg w hw

theorem max_bound_in_half_plane {w : ℂ} (hw : 1 / 2 < w.re) :
    0 < max (1 / 4 : ℝ) (3 / 4 - w.re / 2) ∧ max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < 1 / 2 ∧
      1 - max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < w.re := by
  refine ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith), ?_⟩
  have := le_max_right (1 / 4 : ℝ) (3 / 4 - w.re / 2)
  linarith

theorem analytic_continuation_extension_additive_combinatorics_sieve {F : ℂ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w := by
  choose! G h_log_height_bound_8 h_option_equiv_eq using h
  set d : ℂ → ℝ := fun w => max (1 / 4 : ℝ) (3 / 4 - w.re / 2) with hd
  have h_log_height_bound_7 : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < 1 / 2 → 0 < δ₂ → δ₂ < 1 / 2 →
      EqOn (G δ₁) (G δ₂) {w : ℂ | 1 - min δ₁ δ₂ < w.re} := by
    intro δ₁ δ₂ h₁ h₁' h₂ h₂'
    refine analytic_continuation_half_plane_additive_combinatorics_sieve (by linarith [lt_min h₁ h₂])
      ((h_log_height_bound_8 δ₁ h₁ h₁').mono fun w hw => ?_) ((h_log_height_bound_8 δ₂ h₂ h₂').mono fun w hw => ?_)
      fun w hw => (h_option_equiv_eq δ₁ h₁ h₁' w hw).trans (h_option_equiv_eq δ₂ h₂ h₂' w hw).symm
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_left δ₁ δ₂]
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_right δ₁ δ₂]
  refine ⟨fun w => G (d w) w, fun w₀ hw₀ => ?_, fun w hw => ?_⟩
  · have h_im_lt_half_eps : 1 / 2 < w₀.re := hw₀
    obtain ⟨h0, h1, h2⟩ := max_bound_in_half_plane h_im_lt_half_eps
    have hopen : IsOpen ({w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re}) :=
      (half_plane_is_open_additive_combinatorics_sieve _).inter (half_plane_is_open_additive_combinatorics_sieve _)
    have hmem : w₀ ∈ {w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re} := ⟨h2, h_im_lt_half_eps⟩
    have heq : (fun w => G (d w) w) =ᶠ[𝓝 w₀] G (d w₀) := by
      filter_upwards [hopen.mem_nhds hmem] with w ⟨hw1, exists_lift_with_decomposition⟩
      obtain ⟨drop_first_var_aeval, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := max_bound_in_half_plane exists_lift_with_decomposition
      refine h_log_height_bound_7 (d w) (d w₀) drop_first_var_aeval ceiling_quotient_formula h0 h1 ?_
      simp only [mem_ofPred_eq]
      rcases min_choice (d w) (d w₀) with hm | hm <;> rw [hm]
      · exact degree_formula_local_embedding_approximation
      · exact hw1
    have hda : DifferentiableAt ℂ (G (d w₀)) w₀ :=
      (h_log_height_bound_8 (d w₀) h0 h1).differentiableAt ((half_plane_is_open_additive_combinatorics_sieve _).mem_nhds h2)
    exact (heq.differentiableAt_iff.2 hda).differentiableWithinAt
  · have hw' : 1 / 2 < w.re := by linarith
    obtain ⟨drop_first_var_aeval, ceiling_quotient_formula, -⟩ := max_bound_in_half_plane hw'
    exact h_option_equiv_eq (d w) drop_first_var_aeval ceiling_quotient_formula w hw

end additive_combinatorics_sieve

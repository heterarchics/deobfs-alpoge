module

public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework

open entropy_decomposition_determinant normed_smul_metric_space

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem dist_squared_bound_via_epsilon {x₁ x₂ Φ R : X} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (h₁ : norm_from_origin x₁ ≤ s + ε)
    (h₂ : norm_from_origin x₂ ≤ s + ε) (hΦ : dist Φ R ≤ s + ε) (h₁' : s ^ 2 - ε ≤ inner_product_form Φ x₁) (h₂' : s ^ 2 - ε ≤ inner_product_form Φ x₂)
    (hR : inner_product_form R (x₁ ⊞₂ x₂) ≤ norm_from_origin (x₁ ⊞₂ x₂) * ε) : dist x₁ x₂ ^ 2 ≤ 8 * ε * (3 * s + 2 * ε + 1) := by
  have hb := additive_pairing Φ x₁ x₂
  have hl : inner_product_form (x₁ ⊞₂ x₂) Φ - inner_product_form (x₁ ⊞₂ x₂) R ≤ norm_from_origin (x₁ ⊞₂ x₂) * dist Φ R := inner_lipschitz_in_second_arg _ _ _
  rw [inner_symm_normed_cone_structure (x₁ ⊞₂ x₂) Φ, inner_symm_normed_cone_structure (x₁ ⊞₂ x₂) R] at hl
  have hn := norm_nonneg_normed_cone_structure_3 (x₁ ⊞₂ x₂)
  have hn₁ := norm_nonneg_normed_cone_structure_3 x₁
  have hn₂ := norm_nonneg_normed_cone_structure_3 x₂
  have key : 2 * (s ^ 2 - ε) ≤ norm_from_origin (x₁ ⊞₂ x₂) * (s + 2 * ε) := by nlinarith
  have hd : dist x₁ x₂ ^ 2 = 2 * (norm_from_origin x₁ ^ 2 + norm_from_origin x₂ ^ 2) - norm_from_origin (x₁ ⊞₂ x₂) ^ 2 := by
    rw [dist_sq_expansion_normed_cone_structure, norm_sq_expansion]; ring
  have hsq : norm_from_origin x₁ ^ 2 + norm_from_origin x₂ ^ 2 ≤ 2 * (s + ε) ^ 2 := by nlinarith
  rw [hd]
  rcases le_or_gt (s ^ 2) ε with orthogonal_bracket_yields_scalar | orthogonal_bracket_yields_scalar
  · nlinarith
  · have hpos : 0 < s + 2 * ε := by nlinarith
    have transfer_prop_a : (2 * (s ^ 2 - ε)) ^ 2 ≤ (norm_from_origin (x₁ ⊞₂ x₂) * (s + 2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) key 2
    have coefficients_realizable_as_mvpolynomials : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
        (2 * (s ^ 2 - ε)) ^ 2 := by
      nlinarith [mul_nonneg hε hs, mul_nonneg (mul_nonneg hε hs) hs, mul_nonneg (mul_nonneg hε hε) hs,
        mul_nonneg hε (mul_nonneg hε hε)]
    have hq : 4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1) ≤ norm_from_origin (x₁ ⊞₂ x₂) ^ 2 := by
      have h3 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
          norm_from_origin (x₁ ⊞₂ x₂) ^ 2 * (s + 2 * ε) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    nlinarith

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework

end

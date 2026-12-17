module

public import Proofs.fourier_bounded_variation
public import Proofs.exp_norm_complex_diff
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace spectral_character_approximation.shifted_integrability

open Complex MeasureTheory spectral_character_approximation.fourier_analysis

theorem integrability_of_shifted_function {G : Type*} [Group G] [Fintype G] {T : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : measurable_bounded_variation_support T F) (σ : G) (c : ℝ) :
    Integrable fun t : ℝ => complex_group_autocorrelation T F σ (c + t * I) := by
  have hbound : ∀ τ, ∃ M, ∀ u ∈ Set.Icc 0 T, |F τ u| ≤ M := fun τ => by
    obtain ⟨_, hbv, _⟩ := hF τ
    refine ⟨|F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
    have h := hbv.dist_le hu ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at h
    have h' := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have log_height_bound : ∀ τ, Integrable fun t : ℝ =>
      laplace_transform_fourier_analysis T (F (σ * τ)) (c + t * I) * laplace_transform_fourier_analysis T (F τ) (-(c + t * I)) := by
    intro τ
    obtain ⟨hm1, h_sigma_tau_2, _⟩ := hF (σ * τ)
    obtain ⟨exponential_inverse_for_level_two, h_exp_inverse, _⟩ := hF τ
    obtain ⟨gram_determinant_properties, hM1⟩ := hbound (σ * τ)
    obtain ⟨M2, hM2⟩ := hbound τ
    have moller_column_decomposition := (complex_differentiability_of_integral hT.le hm1 hM1).continuous
    have modular_difference_expression_derivative := (complex_differentiability_of_integral hT.le exponential_inverse_for_level_two hM2).continuous
    obtain ⟨C1, spectrum_map_comp⟩ := fourier_bounded_variation_decay hT hm1 h_sigma_tau_2 c c
    obtain ⟨galois_ring_of_integers, implication_chain⟩ := fourier_bounded_variation_decay hT exponential_inverse_for_level_two h_exp_inverse (-c) (-c)
    have hcont : Continuous fun t : ℝ =>
        laplace_transform_fourier_analysis T (F (σ * τ)) (c + t * I) * laplace_transform_fourier_analysis T (F τ) (-(c + t * I)) := by
      fun_prop
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
      (by norm_num [Module.finrank_self])).const_mul (C1 * galois_ring_of_integers)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h1 := spectrum_map_comp c t le_rfl le_rfl
    have h2 := implication_chain (-c) (-t) le_rfl le_rfl
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [abs_neg] at h2
    rw [norm_mul, Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, hneg]
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖laplace_transform_fourier_analysis T (F (σ * τ)) (c + t * I)‖ * ‖laplace_transform_fourier_analysis T (F τ) (↑(-c) + ↑(-t) * I)‖
        ≤ C1 / (1 + |t|) * (galois_ring_of_integers / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C1 * galois_ring_of_integers * ((1 + |t|) ^ 2)⁻¹ := by field_simp
  simp only [complex_group_autocorrelation]
  exact integrable_finset_sum _ fun τ _ => log_height_bound τ

end spectral_character_approximation.shifted_integrability

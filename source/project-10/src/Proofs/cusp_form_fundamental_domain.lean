module
public import Proofs.cusp_form_zero_set

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma fundamental_domain_measurable_valuation_height_bounds_5 : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  refine measurableEmbedding_coe.measurableSet_image.mpr (IsClosed.measurableSet ?_)
  exact (isClosed_le continuous_const (Complex.continuous_normSq.comp continuous_coe)).inter
    (isClosed_le (continuous_abs.comp continuous_re) continuous_const)

private lemma norm_squared_2pi_i_c (c : ℕ) :
    ‖(c : ℂ) * (2 * π * Complex.I)‖ₑ ^ 2 = ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  simp [Complex.norm_real, abs_of_pos pi_pos]
  ring

theorem cusp_form_fundamental_domain_integral (hE : cusp_form_analyticity) (hA : area_formula_fiber_cardinality_valuation_height_bounds_5_2) {M : ℕ}
    (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0)
    (hf : coeffs_match_qexpansion f a) (σ : SL(2, ℤ)) :
    AEMeasurable (fun w : ℂ => (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * period_function a (σ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)) ∧
    ∫⁻ w : ℂ, (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * period_function a (σ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞) =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) ModularGroup.fd := by
  set F : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with hF
  set g : ℂ → ℂ := fun z => (c : ℂ) * period_function a (σ • ofComplex z) with hg
  set U : Set ℂ := {z | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hsU : ((↑) : ℍ → ℂ) '' ModularGroup.fd ⊆ U := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  have homogeneous_poly_deriv_at_zero : ∀ z ∈ U, HasDerivAt g ((c : ℂ) * (2 * π * Complex.I * F (ofComplex z))) z := by
    intro z hz
    have h := (hE M f a hM hf).2.1 σ (ofComplex z)
    rw [ofComplex_apply_of_im_pos hz] at h ⊢
    exact h.const_mul (c : ℂ)
  have hdiff : DifferentiableOn ℂ g U := fun z hz => (homogeneous_poly_deriv_at_zero z hz).differentiableAt.differentiableWithinAt
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have asymptotic_coefficient_limit : {z ∈ U | deriv g z = 0}.Countable := by
    refine (cusp_form_zero_set_countable_valuation_height_bounds_5_3 f ha hf σ).mono ?_
    rintro z ⟨hz, norm_nonneg_z⟩
    refine ⟨hz, ?_⟩
    rw [(homogeneous_poly_deriv_at_zero z hz).deriv] at norm_nonneg_z
    simpa [hc0, pi_ne_zero, Complex.I_ne_zero] using norm_nonneg_z
  obtain ⟨h1, h2⟩ := hA g U _ hUo hdiff hsU fundamental_domain_measurable_valuation_height_bounds_5 asymptotic_coefficient_limit
  refine ⟨h1, h2.trans ?_⟩
  have existence_special_eigenvector : ∀ z ∈ ((↑) : ℍ → ℂ) '' ModularGroup.fd, ‖deriv g z‖ₑ ^ 2 =
      ‖(c : ℂ) * (2 * π * Complex.I)‖ₑ ^ 2 * ‖F (ofComplex z)‖ₑ ^ 2 := by
    intro z hz
    rw [(homogeneous_poly_deriv_at_zero z (hsU hz)).deriv, ← mul_pow, ← enorm_mul]
    congr 2
    ring
  rw [setLIntegral_congr_fun fundamental_domain_measurable_valuation_height_bounds_5 existence_special_eigenvector,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top), norm_squared_2pi_i_c]
  rfl

end valuation_height_bounds_4

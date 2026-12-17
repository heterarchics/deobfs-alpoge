module

public import Proofs.bv_kernel_fourier_decay
public import Proofs.shifted_function_integrable

@[expose] public section

namespace spectral_character_approximation.fourier_analysis

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem has_sum_explicit_formula (D : analytic_input_data sh) (h_approx_cond_14 : additive_combinatorics_sieve.valid_smoothing_weights sh) {T δ : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : measurable_bounded_variation_support T F) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        dirichlet_series_prime_term sh σ (1 / 2 + δ) pj * (correction_function T F σ (pj.2 * Real.log pj.1) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, ∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) *
        (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
          ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) := by
  set c : ℝ := 2 - (1 / 2 + δ) with hc
  have hz : ∀ t : ℝ, (2 : ℂ) - (1 / 2 + δ) + t * I = (c : ℂ) + t * I := fun t => by
    rw [hc]; push_cast; ring
  simp_rw [hz]
  have fiber_product_construction : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), dirichlet_series_prime_term sh σ (1 / 2 + δ) pj *
      cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) =
        dirichlet_series_prime_term sh σ (2 + t * I) pj := by
    intro σ pj t
    unfold dirichlet_series_prime_term
    split_ifs with hp
    · have hp0 : (pj.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
      rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      rw [hc]
      push_cast
      ring
    · simp
  have local_hyp : ∀ σ, Integrable (fun t : ℝ => complex_group_autocorrelation T F σ (c + t * I)) := fun σ =>
    spectral_character_approximation.shifted_integrability.integrability_of_shifted_function hT hF σ c
  have hnorm : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), ‖dirichlet_series_prime_term sh σ (2 + t * I) pj‖ =
      ‖dirichlet_series_prime_term sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := by
    intro σ pj t
    have hasFDeriv_re_of_hasDerivAt : ∀ s y : ℝ, (-(((c : ℂ) + s * I) * (y : ℂ))).re = -(c * y) := fun s y => by
      simp [Complex.mul_re]
    rw [← fiber_product_construction σ pj t, ← fiber_product_construction σ pj 0, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hasFDeriv_re_of_hasDerivAt,
      hasFDeriv_re_of_hasDerivAt]
  obtain ⟨w, h_w_def_2⟩ : ∃ w : G → ℕ × ℕ → ℝ,
      w = fun σ pj => ‖dirichlet_series_prime_term sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := ⟨_, rfl⟩
  have hw : ∀ σ, Summable (w σ) := fun σ => by
    rw [h_w_def_2]
    exact summable_norm_iff.2 (D.power_series_sum_definition σ _ (by norm_num)).summable
  have sigma_property : ∀ (σ : G) (pj : ℕ × ℕ),
      AEStronglyMeasurable (fun t : ℝ => dirichlet_series_prime_term sh σ (2 + t * I) pj) volume := by
    intro σ pj
    have e : (fun t : ℝ => dirichlet_series_prime_term sh σ (2 + t * I) pj) = fun t : ℝ =>
        dirichlet_series_prime_term sh σ (1 / 2 + δ) pj *
          cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) :=
      funext fun t => (fiber_product_construction σ pj t).symm
    rw [e]
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have h_integrable_chi_q : ∀ (σ : G) (pj : ℕ × ℕ), Integrable (fun t : ℝ =>
      complex_group_autocorrelation T F σ (c + t * I) * dirichlet_series_prime_term sh σ (2 + t * I) pj) := by
    intro σ pj
    refine ((local_hyp σ).norm.mul_const (w σ pj)).mono'
      ((local_hyp σ).aestronglyMeasurable.mul (sigma_property σ pj)) (Filter.Eventually.of_forall fun t => ?_)
    exact le_of_eq (by rw [norm_mul, hnorm, h_w_def_2])
  obtain ⟨expressible_with_equality_constraint, hFn⟩ : ∃ expressible_with_equality_constraint : ℕ × ℕ → ℝ → ℂ, expressible_with_equality_constraint = fun (pj : ℕ × ℕ) (t : ℝ) =>
      ∑ σ, complex_group_autocorrelation T F σ (c + t * I) * dirichlet_series_prime_term sh σ (2 + t * I) pj := ⟨_, rfl⟩
  have h_integrable_2 : ∀ pj, Integrable (expressible_with_equality_constraint pj) := fun pj => by
    simp only [hFn]
    exact integrable_finset_sum _ fun σ _ => h_integrable_chi_q σ pj
  have hbound : ∀ pj, ∫ t, ‖expressible_with_equality_constraint pj t‖ ≤
      ∑ σ, (∫ t : ℝ, ‖complex_group_autocorrelation T F σ (c + t * I)‖) * w σ pj := by
    intro pj
    calc ∫ t, ‖expressible_with_equality_constraint pj t‖ ≤ ∫ t : ℝ, ∑ σ, ‖complex_group_autocorrelation T F σ (c + t * I)‖ * w σ pj := by
          refine integral_mono (h_integrable_2 pj).norm
            (integrable_finset_sum _ fun σ _ => (local_hyp σ).norm.mul_const _) fun t => ?_
          simp only [hFn]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => le_of_eq ?_)
          rw [norm_mul, hnorm, h_w_def_2]
      _ = ∑ σ, (∫ t : ℝ, ‖complex_group_autocorrelation T F σ (c + t * I)‖) * w σ pj := by
          rw [integral_finset_sum _ fun σ _ => (local_hyp σ).norm.mul_const _]
          exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _
  have hsum : Summable fun pj => ∫ t, ‖expressible_with_equality_constraint pj t‖ :=
    Summable.of_nonneg_of_le (fun pj => integral_nonneg fun t => norm_nonneg _) hbound
      (summable_sum fun σ _ => (hw σ).mul_left _)
  have h_diff_implies_strict := hasSum_integral_of_summable_integral_norm h_integrable_2 hsum
  have h_has_good_limit_3 : ∀ t : ℝ, ∑' pj, expressible_with_equality_constraint pj t = ∑ σ, complex_group_autocorrelation T F σ (c + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I))) := fun t => by
    simp only [hFn]
    exact (hasSum_sum fun σ _ => (D.power_series_sum_definition σ (2 + t * I) (by norm_num)).mul_left
      (complex_group_autocorrelation T F σ (c + t * I))).tsum_eq
  have log_height_bound : ∀ pj : ℕ × ℕ, ∑ σ : G, dirichlet_series_prime_term sh σ (1 / 2 + δ) pj *
      (correction_function T F σ (pj.2 * Real.log pj.1) : ℂ) = 1 / (2 * Real.pi) * ∫ t, expressible_with_equality_constraint pj t := by
    intro pj
    simp only [hFn]
    rw [integral_finset_sum _ fun σ _ => h_integrable_chi_q σ pj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc dirichlet_series_prime_term sh σ (1 / 2 + δ) pj * (correction_function T F σ (pj.2 * Real.log pj.1) : ℂ) =
          dirichlet_series_prime_term sh σ (1 / 2 + δ) pj * (1 / (2 * Real.pi) * ∫ t : ℝ,
            complex_group_autocorrelation T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [inverse_fourier_recovery hT hF σ c]
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ, dirichlet_series_prime_term sh σ (1 / 2 + δ) pj *
            (complex_group_autocorrelation T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [integral_const_mul]; ring
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ,
            complex_group_autocorrelation T F σ (c + t * I) * dirichlet_series_prime_term sh σ (2 + t * I) pj := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← fiber_product_construction σ pj t]
          ring
  have hfin := h_diff_implies_strict.mul_left ((1 : ℂ) / (2 * Real.pi))
  convert hfin using 1
  · funext pj
    exact log_height_bound pj
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (h_has_good_limit_3 t).symm)

end spectral_character_approximation.fourier_analysis

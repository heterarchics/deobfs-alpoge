import Proofs.mv_power_series_system
import Proofs.slice_differentiable_analytic

namespace multivariable_power_series_bounds

open Complex MvPolynomial

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a b : MvPowerSeries σ ℂ} {F G : (σ → ℂ) → ℂ}

theorem borel_sum_zero_exponent (ξ : σ → ℂ) : multivariable_exponential_character 0 ξ = 1 := by
  simp [multivariable_exponential_character]

theorem borel_sum_multiplicative (d e : σ →₀ ℕ) (ξ : σ → ℂ) : multivariable_exponential_character (d + e) ξ = multivariable_exponential_character d ξ * multivariable_exponential_character e ξ := by
  simp only [multivariable_exponential_character, ← exp_add, ← mul_add, ← Finset.sum_add_distrib, Finsupp.add_apply, Nat.cast_add, add_mul]

theorem borel_sum_shift (d : σ →₀ ℕ) (ξ : σ → ℂ) (t : ℂ) :
    multivariable_exponential_character d (fun j => ξ j + t) = multivariable_exponential_character d ξ * exp (Real.pi * I * t) ^ d.degree := by
  simp only [multivariable_exponential_character, ← exp_nat_mul, ← exp_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finsupp.degree_eq_sum, Nat.cast_sum]
  congr 1
  ring

theorem mv_power_series_has_sum_on_set.const (c : ℂ) : mv_power_series_has_sum_on_set H (MvPowerSeries.C c) fun _ => c := by
  classical
  intro ξ _
  have := hasSum_single (f := fun d : σ →₀ ℕ => MvPowerSeries.coeff d (MvPowerSeries.C c) * multivariable_exponential_character d ξ) 0
    fun d hd => by simp [MvPowerSeries.coeff_C, hd]
  simpa [borel_sum_zero_exponent] using this

theorem mv_power_series_has_sum_on_set.add (ha : mv_power_series_has_sum_on_set H a F) (hb : mv_power_series_has_sum_on_set H b G) :
    mv_power_series_has_sum_on_set H (a + b) fun ξ => F ξ + G ξ := by
  intro ξ hξ
  simpa only [map_add, add_mul] using (ha ξ hξ).add (hb ξ hξ)

private theorem cauchy_product_has_sum_multivariable_power_series_bounds_2 {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A] {f g : A → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2) (s * t) := by
  have h : Summable fun p : A × A => f p.1 * g p.2 :=
    summable_mul_of_summable_norm (summable_norm_iff.2 hf.summable) (summable_norm_iff.2 hg.summable)
  rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable h]
  exact (summable_sum_mul_antidiagonal_of_summable_mul h).hasSum

theorem mv_power_series_has_sum_on_set.mul (ha : mv_power_series_has_sum_on_set H a F) (hb : mv_power_series_has_sum_on_set H b G) :
    mv_power_series_has_sum_on_set H (a * b) fun ξ => F ξ * G ξ := by
  classical
  intro ξ hξ
  convert cauchy_product_has_sum_multivariable_power_series_bounds_2 (ha ξ hξ) (hb ξ hξ) using 2 with d
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, borel_sum_multiplicative]
  ring

theorem mv_power_series_has_sum_on_set.aeval {ι : Type} {a : ι → MvPowerSeries σ ℂ} {F : (σ → ℂ) → ι → ℂ}
    (h : ∀ i, mv_power_series_has_sum_on_set H (a i) fun ξ => F ξ i) (P : MvPolynomial ι ℂ) :
    mv_power_series_has_sum_on_set H (aeval a P) fun ξ => eval (F ξ) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using mv_power_series_has_sum_on_set.const c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

private theorem norm_monotone_in_imaginary_part (d : σ →₀ ℕ) {ξ η : σ → ℂ} (h : ∀ j, (η j).im ≤ (ξ j).im) :
    ‖multivariable_exponential_character d ξ‖ ≤ ‖multivariable_exponential_character d η‖ := by
  simp only [multivariable_exponential_character, norm_exp, Real.exp_le_exp, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, im_sum,
    natCast_re, natCast_im, mul_zero, zero_mul, add_zero, mul_one, sub_zero, zero_sub, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _))
    Real.pi_pos.le

theorem mv_power_series_has_sum_on_set.analytic_on_h_congruence (ha : mv_power_series_has_sum_on_set H a F) (hH : IsOpen H) : AnalyticOnNhd ℂ F H := by
  have h1 : AnalyticOnNhd ℂ (fun ξ => ∑' d, MvPowerSeries.coeff d a * multivariable_exponential_character d ξ) H := by
    refine ring_automorphism_lifting.K.analytic_of_summable_series_complex_exponential_fundamentals hH (fun d => Differentiable.differentiableOn ?_) fun ξ hξ => ?_
    · unfold multivariable_exponential_character
      fun_prop
    · have hc : Continuous fun t : ℝ => fun j => ξ j - t * I := by fun_prop
      have hm : ∀ᶠ t : ℝ in nhds 0, (fun j => ξ j - t * I) ∈ H :=
        hc.continuousAt.eventually (hH.mem_nhds (by simpa using hξ))
      obtain ⟨t, ht, t0⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      refine ⟨_, summable_norm_iff.2 (ha _ ht).summable, ?_⟩
      have hx : ∀ᶠ x : σ → ℂ in nhds ξ, ∀ j, (ξ j).im - t < (x j).im :=
        Filter.eventually_all.2 fun j => ContinuousAt.eventually_lt continuousAt_const
          (continuous_im.comp (continuous_apply j)).continuousAt (sub_lt_self _ t0)
      filter_upwards [hx] with x hx d
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_monotone_in_imaginary_part d fun j => by simpa using (hx j).le) (norm_nonneg _)
  exact h1.congr hH fun ξ hξ => (ha ξ hξ).tsum_eq

end multivariable_power_series_bounds

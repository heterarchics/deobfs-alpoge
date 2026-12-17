import Proofs.discriminant_height_main

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

private lemma integral_monotone_in_g {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    U.top_val g ≤ U.top_val h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

private lemma integral_bounded_by_upper_integral {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) {s : Set (complex_vector_main_multivariable_approximation n)}
    (hs : MeasurableSet s) (σ : complex_vector_main_multivariable_approximation n → X) (hσ : ∀ ξ ∈ s, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (g : X → ℝ≥0∞) :
    ∫⁻ ξ in s, g (σ ξ) ≤ U.top_val g :=
  calc ∫⁻ ξ in s, g (σ ξ) ≤ ∫⁻ ξ in s, ∑' x : U.fiber_of_p ξ, g x :=
        setLIntegral_mono' hs fun ξ hξ =>
          ENNReal.le_tsum (f := fun x : U.fiber_of_p ξ => g x) ⟨σ ξ, (hσ ξ hξ).1, (hσ ξ hξ).2⟩
    _ ≤ U.top_val g := setLIntegral_le_lintegral _ _

private lemma complex_enorm_squared (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma norm_sq_exp_bound {l : ℂ} {φ K : ℝ} (hl : l ≠ 0) (h : |φ - Real.log (‖l‖ ^ 2)| ≤ K) :
    (‖l‖ ^ 2)⁻¹ ≤ Real.exp K * Real.exp (-φ) ∧ ‖l‖ ^ 2 ≤ Real.exp K * Real.exp φ := by
  have hpos : 0 < ‖l‖ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)

theorem bound_implies_opaque_discriminant_height_main_3 : bound_implies_opaque_discriminant_height_main_2 := by
  intro f_is_additive mean n X _ U T φ hU hT hφ hl
  obtain ⟨l, h_log_nonneg_11, K, hK⟩ := hl
  refine ⟨Real.exp (2 * K), (Real.exp_pos _).le, ?_⟩
  intro X' _ π e f M h_q ρ τ hπ hf hM hρ h_30 coefficients_realizable_as_mvpolynomials hτ h_condition_4
  obtain ⟨h_intro_var_5, -, hι⟩ := hT
  have hVs : T.V.valid_branch_chart := h_intro_var_5.1
  have h_diff_at_zero : T.V.holomorphic_on_chart T.J := h_intro_var_5.2.2.2.2.1.1
  have j_nonzero : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := h_intro_var_5.2.2.2.2.2.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, sym_implies, -⟩ := h_intro_var_5.2.2.1
    intro x hx
    rw [sym_implies] at hx
    exact hx.1
  obtain ⟨-, h_f_property, -, top_val_eq, -⟩ := (f_is_additive.change n X U T.V T.J hU h_intro_var_5).2.2.2 X' π e hπ
  set S := {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0}
  have hS : S = product_ball h_q ρ ∩ T.base_preimage := by
    ext ζ
    exact ⟨fun h => ⟨h.1, coefficients_realizable_as_mvpolynomials h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have local_smoothness : MeasurableSet S := hS ▸ hτ.1.measurableSet
  set F : complex_vector_main_multivariable_approximation n → ℂ := fun ζ => f (τ ζ) / (T.J (T.ι ζ) * l ζ) with h_theta_zero_linear
  have hden : ∀ ζ ∈ T.base_preimage, T.J (T.ι ζ) * l ζ ≠ 0 := fun ζ hζ =>
    mul_ne_zero (j_nonzero _ (hι.2.2 ζ hζ).1) (hK ζ hζ).1
  have h_exists_f : DifferentiableOn ℂ F S := by
    rw [hS]
    have hfτ : DifferentiableOn ℂ (f ∘ τ) (product_ball h_q ρ ∩ T.base_preimage) := h_f_property f hf _ _ hτ
    have h_det_ratio_eq_j : DifferentiableOn ℂ (T.J ∘ T.ι) T.base_preimage := h_diff_at_zero _ _ hι
    refine (hfτ.mul (((h_det_ratio_eq_j.mono inter_subset_right).mul (h_log_nonneg_11.mono inter_subset_right)).inv
      fun ζ hζ => hden ζ hζ.2)).congr fun ζ _ => ?_
    simp [h_theta_zero_linear, div_eq_mul_inv]
  have h_mean := mean n h_q ρ T.V.Δ F hρ h_30.2 h_exists_f
  set g : X' → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z / T.J (π z)‖ ^ 2 * Real.exp (-φ (π z))) with g_def
  have h_quotient_eq_3 : ∀ z ∈ π ⁻¹' T.V.Ω, ContinuousAt π z := fun z hz => hπ.1.continuousAt (hVU hz)
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) :=
    (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X' (U.pull π) (f_is_additive.cover n X X' U π e hU.1 hπ).1).2.2.2.2.2.1 f hf
  have height_sum_bound_3 : ContinuousOn T.J T.V.Ω := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X T.V hVs).2.2.2.2.2.1 T.J h_diff_at_zero
  have h_continuous_5 : ContinuousOn (fun z => T.J (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (height_sum_bound_3 (π z) hz).comp (h_quotient_eq_3 z hz).continuousWithinAt fun _ hw => hw
  have h_phi_eq_comp : ContinuousOn (fun z => φ (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hφ (π z) (hVU hz)).comp (h_quotient_eq_3 z hz).continuousWithinAt fun _ hw => hVU hw
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g (π ⁻¹' T.V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((hfc.mono (preimage_mono hVU)).div h_continuous_5 fun z hz => j_nonzero _ hz).norm.pow 2).mul h_phi_eq_comp.neg.rexp)
  have hFg : ∀ ζ ∈ S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K) * g (τ ζ) := by
    intro ζ hζ
    have hζ' : ζ ∈ product_ball h_q ρ ∩ T.base_preimage := hS ▸ hζ
    have pushforward_nonzero := (hK ζ hζ'.2).1
    rw [complex_enorm_squared, g_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simp only [h_theta_zero_linear, h_condition_4 ζ hζ']
    rw [← div_div, norm_div (f (τ ζ) / _), div_pow, div_eq_mul_inv]
    calc ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (‖l ζ‖ ^ 2)⁻¹
        ≤ ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (Real.exp K * Real.exp (-φ (T.ι ζ))) :=
          mul_le_mul_of_nonneg_left (norm_sq_exp_bound pushforward_nonzero (hK ζ hζ'.2).2).1 (by positivity)
      _ = Real.exp K * (‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * Real.exp (-φ (T.ι ζ))) := by ring
  have h_vec_mul_zero_2 : (T.V.pull π).top_val g ≤ M := by
    rw [top_val_eq g alg_elem_in_bot_over_alg_closed]
    refine le_trans (integral_monotone_in_g _ fun z => ?_) hM
    rw [complex_enorm_squared, complex_enorm_squared, g_def, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases j_squared_eq_neg_one : T.J (π z) = 0
    · rw [j_squared_eq_neg_one, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [← mul_assoc, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hint : ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K * M) := by
    calc ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ∫⁻ ζ in S, ENNReal.ofReal (Real.exp K) * g (τ ζ) := setLIntegral_mono' local_smoothness hFg
      _ = ENNReal.ofReal (Real.exp K) * ∫⁻ ζ in S, g (τ ζ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp K) * M := by
          gcongr
          exact (integral_bounded_by_upper_integral (T.V.pull π) local_smoothness τ (hS ▸ hτ.2.2) g).trans h_vec_mul_zero_2
      _ = ENNReal.ofReal (Real.exp K * M) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
  have hA : ‖F h_q‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ Real.exp K * M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h_mean.trans hint)
  have linear_le_tower := (norm_sq_exp_bound (hK h_q h_30).1 (hK h_q h_30).2).2
  have hfeq : ‖f (τ h_q)‖ ^ 2 = ‖F h_q‖ ^ 2 * (‖T.J (T.ι h_q)‖ ^ 2 * ‖l h_q‖ ^ 2) := by
    have : f (τ h_q) = F h_q * (T.J (T.ι h_q) * l h_q) := (div_mul_cancel₀ _ (hden h_q h_30)).symm
    rw [this, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖f (τ h_q)‖ ^ 2 * ∏ i, ρ i ^ 2 = (‖F h_q‖ ^ 2 * ∏ i, ρ i ^ 2) * (‖T.J (T.ι h_q)‖ ^ 2 * ‖l h_q‖ ^ 2) := by
        rw [hfeq]; ring
    _ ≤ (Real.exp K * M) * (‖T.J (T.ι h_q)‖ ^ 2 * (Real.exp K * Real.exp (φ (T.ι h_q)))) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left linear_le_tower (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (2 * K) * M * Real.exp (φ (T.ι h_q)) * ‖T.J (T.ι h_q)‖ ^ 2 := by
        rw [show 2 * K = K + K by ring, Real.exp_add]; ring

end bounded_height_framework.height_bound_conjectures_2.adelic_structure

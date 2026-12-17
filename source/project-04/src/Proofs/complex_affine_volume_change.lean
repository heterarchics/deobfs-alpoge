import Proofs.discriminant_height_main

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation cauchy_integral_torus)

variable {n : ℕ}

private def affine_combination_on_fin_tuple (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) (w : complex_vector_main_multivariable_approximation n) : complex_vector_main_multivariable_approximation n := fun i => h_q i + (ρ i : ℂ) * w i

private lemma affine_combination_differentiable (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) : Differentiable ℂ (affine_combination_on_fin_tuple h_q ρ) := by
  unfold affine_combination_on_fin_tuple
  exact differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul (differentiable_apply i))

private def complex_affine_equiv_map (h_q : complex_vector_main_multivariable_approximation n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) : complex_vector_main_multivariable_approximation n ≃ᵐ complex_vector_main_multivariable_approximation n where
  toFun := affine_combination_on_fin_tuple h_q ρ
  invFun z i := (z i - h_q i) / ρ i
  left_inv w := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [affine_combination_on_fin_tuple]
    field_simp
    ring
  right_inv z := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [affine_combination_on_fin_tuple]
    field_simp
    ring
  measurable_toFun := (affine_combination_differentiable h_q ρ).continuous.measurable
  measurable_invFun := by
    change Measurable fun (z : complex_vector_main_multivariable_approximation n) (i : Fin n) => (z i - h_q i) / (ρ i : ℂ)
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).sub_const _).div_const _

private lemma complex_affine_map_volume (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure ℂ).map (fun z => a + (r : ℂ) * z) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
  have h : (fun z : ℂ => a + (r : ℂ) * z) = (a + ·) ∘ (r • ·) := by
    funext z
    simp [Complex.real_smul]
  rw [h, ← Measure.map_map (measurable_const_add a) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self,
    Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact (measurable_const_add a).aemeasurable

private lemma scaled_complex_volume_sigma_finite (c : ℝ) : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℂ)) := by
  rw [show ENNReal.ofReal c • (volume : Measure ℂ) = c.toNNReal • volume from (ENNReal.smul_def _ _).symm]
  infer_instance

private lemma complex_affine_map_volume_product (h_q : complex_vector_main_multivariable_approximation n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) :
    (volume : Measure (complex_vector_main_multivariable_approximation n)).map (affine_combination_on_fin_tuple h_q ρ) = (∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹) • volume := by
  have hσ : ∀ i, SigmaFinite ((volume : Measure ℂ).map (fun z => h_q i + (ρ i : ℂ) * z)) := fun i => by
    rw [complex_affine_map_volume _ (hρ i)]
    exact scaled_complex_volume_sigma_finite _
  have key := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure ℂ))
    (f := fun i z => h_q i + (ρ i : ℂ) * z) (fun i => by fun_prop)
  have hσ' : ∀ i, SigmaFinite (ENNReal.ofReal (ρ i ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i =>
    scaled_complex_volume_sigma_finite _
  simp only [complex_affine_map_volume _ (hρ _)] at key
  change (Measure.pi fun _ : Fin n => (volume : Measure ℂ)).map (affine_combination_on_fin_tuple h_q ρ) = _
  rw [show affine_combination_on_fin_tuple h_q ρ = fun x i => h_q i + (ρ i : ℂ) * x i from rfl, key]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, volume_pi, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

private lemma integral_change_of_variables_affine (h_q : complex_vector_main_multivariable_approximation n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : complex_vector_main_multivariable_approximation n → ℝ≥0∞) :
    ∫⁻ z in product_ball h_q ρ, f z = (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∫⁻ w in ball 0 1, f (affine_combination_on_fin_tuple h_q ρ w) := by
  have h_one_le_rho : ∀ i, ρ i ≠ 0 := fun i => (hρ i).ne'
  set e := complex_affine_equiv_map h_q h_one_le_rho
  have H_product_rule : (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos (hρ i) 2).ne', ENNReal.ofReal_one]
  have hvol : (volume : Measure (complex_vector_main_multivariable_approximation n)) = (∏ i, ENNReal.ofReal (ρ i ^ 2)) • volume.map e := by
    rw [show (e : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) = affine_combination_on_fin_tuple h_q ρ from rfl, complex_affine_map_volume_product h_q h_one_le_rho, smul_smul, H_product_rule,
      one_smul]
  have hpre : e ⁻¹' product_ball h_q ρ = ball 0 1 := by
    ext w
    simp only [mem_preimage, product_ball, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    change (∀ i, ‖h_q i + (ρ i : ℂ) * w i - h_q i‖ < ρ i) ↔ _
    refine forall_congr' fun i => ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_iff_lt_one_right (hρ i)
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, e.restrict_map, lintegral_map_equiv, hpre]
  rfl

private lemma unit_ball_volume_lower_bound : 1 ≤ volume (ball (0 : complex_vector_main_multivariable_approximation n) 1) := by
  rw [ball_pi _ one_pos, volume_pi_pi]
  refine Finset.one_le_prod fun i _ => ?_
  rw [Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have : (1 : ℝ≥0) ≤ NNReal.pi := by
    rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]
    linarith [Real.pi_gt_three]
  exact_mod_cast this

private lemma mv_polynomial_differentiable_discriminant_height_main (Δ : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : complex_vector_main_multivariable_approximation n => MvPolynomial.eval ζ Δ := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem mean_value_theorem_bundle_holds : mean_value_theorem_bundle := by
  intro V_smoothness_transfer covering_analytic_ext connected n h_q ρ Δ F hρ hΔ hF
  by_cases htop : ∫⁻ ζ in {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 = ⊤
  · rw [htop]
    exact le_top
  have h_ne_zero_right : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  have hopen : IsOpen (product_ball h_q ρ) := by
    have : product_ball h_q ρ = ⋂ i, (fun ζ : complex_vector_main_multivariable_approximation n => ‖ζ i - h_q i‖) ⁻¹' Iio (ρ i) := by
      ext ζ
      simp [product_ball]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)
  have hcont : Continuous fun ζ : complex_vector_main_multivariable_approximation n => MvPolynomial.eval ζ Δ := (mv_polynomial_differentiable_discriminant_height_main Δ).continuous
  have w_is_open : IsOpen {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ Δ ≠ 0} :=
    hopen.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h_ideal_membership_3, -⟩ := connected n (product_ball h_q ρ) Δ hopen h_ne_zero_right
  obtain ⟨g, hg, squared_polynomial_bound⟩ := covering_analytic_ext n (product_ball h_q ρ) (fun ζ => MvPolynomial.eval ζ Δ) F hopen
    (mv_polynomial_differentiable_discriminant_height_main Δ).differentiableOn nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hF fun _ _ =>
      ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (lt_top_iff_ne_top.2 htop)⟩
  have h_30 : h_q ∈ {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ Δ ≠ 0} := ⟨fun i => by simpa using hρ i, hΔ⟩
  have hint : ∫⁻ ζ in {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 =
      ∫⁻ ζ in product_ball h_q ρ, ENNReal.ofReal (‖g ζ‖ ^ 2) := by
    rw [setLIntegral_congr_fun w_is_open.measurableSet fun ζ hζ => by rw [← squared_polynomial_bound hζ]]
    refine setLIntegral_congr (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (sep_subset _ _), measure_empty], measure_mono_null (fun ζ hζ => ?_) h_ideal_membership_3⟩) |>.trans
      (lintegral_congr fun ζ => ?_)
    · by_contra h
      exact hζ.2 ⟨hζ.1, h⟩
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint, integral_change_of_variables_affine h_q hρ]
  set G := fun w => g (affine_combination_on_fin_tuple h_q ρ w)
  have hmaps : MapsTo (affine_combination_on_fin_tuple h_q ρ) (ball 0 1) (product_ball h_q ρ) := fun w hw i => by
    have hw' : ‖w i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm w i) (mem_ball_zero_iff.1 hw)
    change ‖h_q i + (ρ i : ℂ) * w i - h_q i‖ < ρ i
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_of_lt_one_right (hρ i) hw'
  have hG : DifferentiableOn ℂ G (ball 0 1) :=
    hg.comp (affine_combination_differentiable h_q ρ).differentiableOn hmaps
  have h_sieve_weight := ((V_smoothness_transfer n (ball 0 1) isOpen_ball).1 G hG).2 0 1 one_pos subset_rfl
  have h_min_spec : G 0 = F h_q := by
    have : affine_combination_on_fin_tuple h_q ρ 0 = h_q := by
      funext i
      simp [affine_combination_on_fin_tuple]
    simp only [G, this]
    exact squared_polynomial_bound h_30
  rw [h_min_spec] at h_sieve_weight
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
    mul_comm (∏ i, _)]
  gcongr
  calc ENNReal.ofReal (‖F h_q‖ ^ 2) = ENNReal.ofReal (‖F h_q‖ ^ 2) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (‖F h_q‖ ^ 2) * volume (ball (0 : complex_vector_main_multivariable_approximation n) 1) := by gcongr; exact unit_ball_volume_lower_bound
    _ ≤ _ := h_sieve_weight

end bounded_height_framework.height_bound_conjectures_2.adelic_structure

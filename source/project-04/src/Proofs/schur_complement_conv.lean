import Proofs.viscosity_solution_equiv
import Proofs.norm_integral_bounds_2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

namespace schur_complement_convergence

private lemma squared_norm_continuous_on_complex_vectors : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation; fun_prop

private lemma cone_squared_norm_nonnegativity (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation; positivity

private lemma positive_norm_nonzero {v : complex_vector_main_multivariable_approximation N} (fatou_component : v ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation
  obtain ⟨i, hi⟩ := Function.ne_iff.mp fatou_component
  have hi' : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

private lemma normalized_schur_complement_continuous (y : complex_vector_main_multivariable_approximation N) : Continuous (normalized_schur_complement y) := by
  unfold normalized_schur_complement squared_norm_sum_main_multivariable_approximation dotProduct; fun_prop

private lemma abs_bound_b_e_s {b e c s : ℝ} (he : 0 ≤ e) (valued_unique_under_divisibility : e ≤ c) (hs : 0 ≤ s) :
    b * e * s ≤ |b| * c * s := by
  apply mul_le_mul_of_nonneg_right _ hs
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) he).trans (mul_le_mul_of_nonneg_left valued_unique_under_divisibility (abs_nonneg b))

theorem main_convergence_and_limit_bound (hG : weight_bound_properties) (hF : differential_operator_axiom_holds) (hD : scaling_log_bound)
    (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (hφ : smooth_scale_invariant φ) (x : complex_vector_main_multivariable_approximation N) (ε L : ℝ) (hε : 0 < ε)
    (X : ℕ → ℂ → complex_vector_main_multivariable_approximation N) (hX : ∀ k, C.valid_params_structure x (X k)) (h_log_height_nonneg_3 : ∀ k, X k 0 = x) (h_etale_field : ∀ k, winding_number_integral (X k) ≤ L)
    (Y : ℂ → complex_vector_main_multivariable_approximation N) (hY : DifferentiableOn ℂ Y (ball 0 1)) (h_y_in_weighted_set : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.cone_set)
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) :
    C.valid_params_structure x Y ∧ ∀ θ > 0, ∃ᶠ k in atTop, C.modified_energy_functional δ φ ε (X k) ≤ C.modified_energy_functional δ φ ε Y + θ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_deriv_continuous_2 : ∀ k, DifferentiableOn ℂ (X k) (ball 0 1) := fun k => (hX k).1.1
  have existence_special_eigenvector : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => X k z) atTop (𝓝 (Y z)) := fun z hz => hconv.tendsto_at hz
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ X) (deriv Y) atTop (ball 0 1) :=
    hconv.deriv (Eventually.of_forall h_deriv_continuous_2) isOpen_ball
  have h_decomp_witness : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => deriv (X k) z) atTop (𝓝 (deriv Y z)) :=
    fun z hz => hderiv.tendsto_at hz
  have log_height_nonneg_5 : Y 0 = x := by
    have h := existence_special_eigenvector 0 h0
    simp only [h_log_height_nonneg_3] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  set f : ℕ → ℂ → ℝ := fun k z => squared_norm_sum_main_multivariable_approximation (deriv (X k) z) / squared_norm_sum_main_multivariable_approximation (X k z) with hf
  set g : ℂ → ℝ := fun z => squared_norm_sum_main_multivariable_approximation (deriv Y z) / squared_norm_sum_main_multivariable_approximation (Y z) with hg
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => f k z) atTop (𝓝 (g z)) := by
    intro z hz
    exact ((squared_norm_continuous_on_complex_vectors.tendsto _).comp (h_decomp_witness z hz)).div ((squared_norm_continuous_on_complex_vectors.tendsto _).comp (existence_special_eigenvector z hz))
      (positive_norm_nonzero (h_y_in_weighted_set z hz).1).ne'
  have f_nonneg : ∀ k z, 0 ≤ f k z := fun k z => div_nonneg (cone_squared_norm_nonnegativity _) (cone_squared_norm_nonnegativity _)
  have h_g_nonneg : ∀ z, 0 ≤ g z := fun z => div_nonneg (cone_squared_norm_nonnegativity _) (cone_squared_norm_nonnegativity _)
  set μ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hfi : ∀ k, Integrable (f k) μ := fun k => (hX k).2.2
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hfi k).aestronglyMeasurable)
      (hae.mono fun z hz => hfg z hz)
  have h_l_property_2 : ∀ k, ∫⁻ z, ENNReal.ofReal (f k z) ∂μ = ENNReal.ofReal (winding_number_integral (X k)) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (f_nonneg k))).symm
  have h_liminf_bound : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ liminf (fun k => ENNReal.ofReal (winding_number_integral (X k))) atTop := by
    calc ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, liminf (fun k => ENNReal.ofReal (f k z)) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hae] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hfg z hz)).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal (f k z) ∂μ) atTop :=
          lintegral_liminf_le' (fun k => (hfi k).aemeasurable.ennreal_ofReal)
      _ = liminf (fun k => ENNReal.ofReal (winding_number_integral (X k))) atTop := by simp_rw [h_l_property_2]
  have liminf_integral_bound : liminf (fun k => ENNReal.ofReal (winding_number_integral (X k))) atTop ≤ ENNReal.ofReal L :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (h_etale_field k))
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h_g_nonneg)]
    exact (h_liminf_bound.trans liminf_integral_bound).trans_lt ENNReal.ofReal_lt_top
  have h_valid_params : C.valid_params_structure x Y := ⟨⟨hY, h_y_in_weighted_set⟩, ⟨1, by rw [one_smul, log_height_nonneg_5]⟩, hgi⟩
  have h_winding_integral : ENNReal.ofReal (winding_number_integral Y) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall h_g_nonneg)
  have winding_integral_nonneg : ∀ k, 0 ≤ winding_number_integral (X k) := fun k => integral_nonneg (f_nonneg k)
  have integral_nonneg_2 : 0 ≤ winding_number_integral Y := integral_nonneg h_g_nonneg
  have winding_number_eventually : ∀ t > 0, ∀ᶠ k in atTop, winding_number_integral Y - t ≤ winding_number_integral (X k) := by
    intro t ht
    by_cases hpos : winding_number_integral Y - t ≤ 0
    · exact Eventually.of_forall fun k => hpos.trans (winding_integral_nonneg k)
    · replace hpos := not_le.mp hpos
      have hlt : ENNReal.ofReal (winding_number_integral Y - t) < liminf (fun k => ENNReal.ofReal (winding_number_integral (X k))) atTop := by
        calc ENNReal.ofReal (winding_number_integral Y - t) < ENNReal.ofReal (winding_number_integral Y) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
          _ ≤ _ := h_winding_integral ▸ h_liminf_bound
      filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hk).1.le
  have schur_complement_tendsto : Tendsto (fun k => normalized_schur_complement (X k 0) (deriv (X k) 0)) atTop (𝓝 (normalized_schur_complement (Y 0) (deriv Y 0))) := by
    simp only [h_log_height_nonneg_3, log_height_nonneg_5]
    exact ((normalized_schur_complement_continuous x).tendsto _).comp (h_decomp_witness 0 h0)
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  have h_integral_bound : ∀ t > 0, ∀ᶠ k in atTop, C.weighted_log_integral δ φ Y ≤ C.weighted_log_integral δ φ (X k) + t := by
    intro t ht
    set K := |b| * (|L| + winding_number_integral Y) with hK
    have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg b) (add_nonneg (abs_nonneg L) integral_nonneg_2)
    set s := t / (4 * (K + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hKs : K * s ≤ t / 4 := by
      rw [hs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set r := Real.exp (-s) with hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    have h_log_neg : -Real.log r = s := by rw [hr, Real.log_exp, neg_neg]
    have hlim := norm_integral_bounds_2.tendsto_weighted_log_integral hF C δ φ hφ X Y (fun k => (hX k).1)
      ⟨hY, h_y_in_weighted_set⟩ hconv r hr1
    have aeval_height_bound_height_valuation_bounds := hlim.eventually (Ioi_mem_nhds (by linarith : C.weighted_log_integral δ φ (fun z => Y (r * z)) - t / 4 <
      C.weighted_log_integral δ φ (fun z => Y (r * z))))
    filter_upwards [aeval_height_bound_height_valuation_bounds] with k hk
    have h_abs_le := abs_le.mp (hb x Y h_valid_params r hr1).2.2
    have h_dim_bound := abs_le.mp (hb x (X k) (hX k) r hr1).2.2
    rw [h_log_neg] at h_abs_le h_dim_bound
    have h1 : b * winding_number_integral Y * s ≤ |b| * winding_number_integral Y * s := abs_bound_b_e_s integral_nonneg_2 le_rfl hs0.le
    have h2 : b * winding_number_integral (X k) * s ≤ |b| * |L| * s := abs_bound_b_e_s (winding_integral_nonneg k) ((h_etale_field k).trans (le_abs_self L)) hs0.le
    have h3 : K * s = |b| * |L| * s + |b| * winding_number_integral Y * s := by rw [hK]; ring
    linarith [h_abs_le.1, h_abs_le.2, h_dim_bound.1, h_dim_bound.2]
  refine ⟨h_valid_params, fun θ hθ => ?_⟩
  have h1 := schur_complement_tendsto.eventually (Iio_mem_nhds (by linarith : normalized_schur_complement (Y 0) (deriv Y 0) <
    normalized_schur_complement (Y 0) (deriv Y 0) + θ / 3))
  have h2 := h_integral_bound (θ / 3) (by positivity)
  have h3 := winding_number_eventually (θ / (3 * ε)) (by positivity)
  refine Eventually.frequently ?_
  filter_upwards [h1, h2, h3] with k from_membership transfer_prop_a k_at_least_three
  have h4 : ε * (winding_number_integral Y - θ / (3 * ε)) ≤ ε * winding_number_integral (X k) := mul_le_mul_of_nonneg_left k_at_least_three hε.le
  have h5 : ε * (θ / (3 * ε)) = θ / 3 := by field_simp
  rw [mul_sub, h5] at h4
  unfold kahler_pair.modified_energy_functional
  linarith

end schur_complement_convergence

end bounded_height_framework.main_multivariable_approximation

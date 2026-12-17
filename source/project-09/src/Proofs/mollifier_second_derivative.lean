import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.mollification_second_derivative

variable {n : ℕ}

private def bilinear_eval_via_continuous_maps (u : complex_vector_main_multivariable_approximation n) : (complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) u)

private def symmetrized_bilinear_eval : (complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ∑ j, (bilinear_eval_via_continuous_maps (standard_basis_vector_main_multivariable_approximation j) + bilinear_eval_via_continuous_maps (I • standard_basis_vector_main_multivariable_approximation j))

private theorem iterated_fderiv_eq_laplacian (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) :
    directional_second_deriv_sum f y = symmetrized_bilinear_eval (fderiv ℝ (fderiv ℝ f) y) := by
  have h : ∀ j, complex_hessian_quadratic_form_main_multivariable_approximation f y (standard_basis_vector_main_multivariable_approximation j) = (fderiv ℝ (fderiv ℝ f) y (standard_basis_vector_main_multivariable_approximation j) (standard_basis_vector_main_multivariable_approximation j) +
      fderiv ℝ (fderiv ℝ f) y (I • standard_basis_vector_main_multivariable_approximation j) (I • standard_basis_vector_main_multivariable_approximation j)) / 4 := fun j => rfl
  simp only [directional_second_deriv_sum, h, symmetrized_bilinear_eval, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply, bilinear_eval_via_continuous_maps, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem continuous_smul_comp_translation {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : complex_vector_main_multivariable_approximation n → ℝ} (h_teichmuller_mem : Continuous ρ) {K : complex_vector_main_multivariable_approximation n → H} {W : Set (complex_vector_main_multivariable_approximation n)} (hW : IsOpen W)
    (hK : ContinuousOn K W) {x : complex_vector_main_multivariable_approximation n} {s : ℝ} (hx : ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    Continuous (fun ζ => ρ ζ • K (x + s • ζ)) := by
  apply continuous_of_tsupport
  intro ζ hζ
  have hζ' : ζ ∈ tsupport ρ := tsupport_smul_subset_left _ _ hζ
  apply ContinuousAt.smul h_teichmuller_mem.continuousAt
  exact ContinuousAt.comp (f := fun ζ => x + s • ζ) (g := K)
    (hK.continuousAt (hW.mem_nhds (hx ζ hζ'))) (by fun_prop)

private theorem has_fderiv_mollified_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : complex_vector_main_multivariable_approximation n → ℝ} (h_teichmuller_mem : Continuous ρ) (h_power_eq : HasCompactSupport ρ) {G : complex_vector_main_multivariable_approximation n → F}
    {W : Set (complex_vector_main_multivariable_approximation n)} (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) {s δ : ℝ} {z : complex_vector_main_multivariable_approximation n} (hδ : 0 < δ)
    (hsub : ∀ x ∈ closedBall z δ, ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    HasFDerivAt (fun x => ∫ ζ, ρ ζ • G (x + s • ζ)) (∫ ζ, ρ ζ • fderiv ℝ G (z + s • ζ)) z := by
  have hKc : IsCompact (tsupport ρ) := h_power_eq
  have hLc : IsCompact ((fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ)) :=
    ((isCompact_closedBall z δ).prod hKc).image (by fun_prop)
  have three_div_sqrt_t : (fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ) ⊆ W := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    exact hsub x hx ζ hζ
  have hG' : ContinuousOn (fderiv ℝ G) W := hG.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hG'.mono three_div_sqrt_t)
  have hdiff : ∀ y ∈ W, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    (((hG.differentiableOn one_ne_zero) y hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  have hz : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ W := fun ζ hζ => hsub z (mem_closedBall_self hδ.le) ζ hζ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z δ) (bound := fun ζ => ‖ρ ζ‖ * B)
    (F' := fun x ζ => ρ ζ • fderiv ℝ G (x + s • ζ)) (ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds z hδ] with x hx
    exact (continuous_smul_comp_translation h_teichmuller_mem hW hG.continuousOn
      (fun ζ hζ => hsub x (ball_subset_closedBall hx) ζ hζ)).aestronglyMeasurable
  · exact (continuous_smul_comp_translation h_teichmuller_mem hW hG.continuousOn hz).integrable_of_hasCompactSupport
      (h_power_eq.smul_right (f' := fun ζ => G (z + s • ζ)))
  · exact (continuous_smul_comp_translation h_teichmuller_mem hW hG' hz).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    rw [norm_smul]
    by_cases hζ : ζ ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hB _ ⟨(x, ζ), ⟨ball_subset_closedBall hx, hζ⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hζ]
      simp
  · exact (h_teichmuller_mem.integrable_of_hasCompactSupport h_power_eq).norm.mul_const B
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    by_cases hζ : ζ ∈ tsupport ρ
    · have h1 := (hdiff _ (hsub x (ball_subset_closedBall hx) ζ hζ)).comp x
        ((hasFDerivAt_id x).add_const (s • ζ))
      have h2 := h1.const_smul (ρ ζ)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    · have h0 : ρ ζ = 0 := image_eq_zero_of_notMem_tsupport hζ
      simp only [h0, zero_smul]
      exact hasFDerivAt_const _ _

theorem continuous_on_second_derivative {n : ℕ} {v : complex_vector_main_multivariable_approximation n → ℝ} {U : Set (complex_vector_main_multivariable_approximation n)} (hU : IsOpen U)
    (boolean_component_weight : ∀ x ∈ U, ContDiffAt ℝ 2 v x) : ContinuousOn (directional_second_deriv_sum v) U := by
  have global_presentation_existence_conjecture_trivial : ContDiffOn ℝ 2 v U := fun x hx => (boolean_component_weight x hx).contDiffWithinAt
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (global_presentation_existence_conjecture_trivial.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have : directional_second_deriv_sum v = fun y => symmetrized_bilinear_eval (fderiv ℝ (fderiv ℝ v) y) := funext (iterated_fderiv_eq_laplacian v)
  rw [this]
  exact symmetrized_bilinear_eval.continuous.comp_continuousOn h

private theorem mollifier_has_compact_support {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : radial_mollifier ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall (0 : complex_vector_main_multivariable_approximation n) 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

theorem mollification_commutes_with_second_derivative {n : ℕ} {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : radial_mollifier ρ) {v : complex_vector_main_multivariable_approximation n → ℝ} {z : complex_vector_main_multivariable_approximation n}
    {s : ℝ} (hs : 0 < s) (boolean_component_weight : ∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) :
    directional_second_deriv_sum (mollified_function_value ρ s v) z = mollified_function_value ρ s (directional_second_deriv_sum v) z := by
  have h_teichmuller_mem : Continuous ρ := hρ.1.continuous
  have h_power_eq : HasCompactSupport ρ := mollifier_has_compact_support hρ
  obtain ⟨r', h_scaling_bound, hr'⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set δ := s * (1 - r') / 2 with h_det_eq_5
  have hδ : 0 < δ := by
    have : 0 < 1 - r' := by linarith
    positivity
  have w_ball_membership : ∀ x ∈ closedBall z (2 * δ), ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ ball z s := by
    intro x hx ζ hζ
    have h1 : ‖ζ‖ < r' := mem_ball_zero_iff.mp (hr' hζ)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x + s • ζ - z‖ = ‖(x - z) + s • ζ‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖s • ζ‖ := norm_add_le _ _
      _ = ‖x - z‖ + s * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ < s := by nlinarith
  have global_presentation_existence_conjecture_trivial : ContDiffOn ℝ 2 v (ball z s) := fun x hx => (boolean_component_weight x hx).contDiffWithinAt
  have hv1 : ContDiffOn ℝ 1 v (ball z s) := global_presentation_existence_conjecture_trivial.of_le (by norm_num)
  have h_etale_chart_2 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball z s) := global_presentation_existence_conjecture_trivial.fderiv_of_isOpen isOpen_ball (by norm_num)
  have first_map_eq : ∀ x ∈ ball z δ,
      HasFDerivAt (mollified_function_value ρ s v) (∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ)) x := by
    intro x hx
    refine has_fderiv_mollified_integral h_teichmuller_mem h_power_eq isOpen_ball hv1 hδ (z := x) (fun x' hx' ζ hζ => w_ball_membership x' ?_ ζ hζ)
    rw [mem_closedBall] at hx' ⊢
    have := dist_triangle x' x z
    rw [mem_ball] at hx
    linarith
  have hfd : fderiv ℝ (mollified_function_value ρ s v) =ᶠ[𝓝 z] fun x => ∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ) := by
    filter_upwards [ball_mem_nhds z hδ] with x hx using (first_map_eq x hx).fderiv
  have h_second_in_k0 := has_fderiv_mollified_integral h_teichmuller_mem h_power_eq isOpen_ball h_etale_chart_2 hδ (z := z)
    (fun x' hx' ζ hζ => w_ball_membership x' (closedBall_subset_closedBall (by linarith) hx') ζ hζ)
  have h2 : fderiv ℝ (fderiv ℝ (mollified_function_value ρ s v)) z =
      ∫ ζ, ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ) := by
    rw [hfd.fderiv_eq]
    exact h_second_in_k0.fderiv
  have local_cont_diff_congruence_2 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball z s) :=
    h_etale_chart_2.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hint : Integrable (fun ζ => ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ)) :=
    (continuous_smul_comp_translation h_teichmuller_mem isOpen_ball local_cont_diff_congruence_2
      (fun ζ hζ => w_ball_membership z (mem_closedBall_self (by linarith)) ζ hζ)).integrable_of_hasCompactSupport
      (h_power_eq.smul_right (f' := fun ζ => fderiv ℝ (fderiv ℝ v) (z + s • ζ)))
  rw [iterated_fderiv_eq_laplacian, h2, ← symmetrized_bilinear_eval.integral_comp_comm hint]
  simp only [map_smul, ← iterated_fderiv_eq_laplacian, smul_eq_mul]
  rfl

private theorem ball_integral_scaling_identity (g : complex_vector_main_multivariable_approximation n → ENNReal) (z : complex_vector_main_multivariable_approximation n) {s : ℝ} (hs : 0 < s) :
    volume (ball z s) * ∫⁻ ζ in ball (0 : complex_vector_main_multivariable_approximation n) 1, g (z + s • ζ) =
      volume (ball (0 : complex_vector_main_multivariable_approximation n) 1) * ∫⁻ x in ball z s, g x := by
  set T : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n := fun ζ => z + s • ζ with ht_def
  have hT : MeasurableEmbedding T :=
    ((MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addLeft z)).measurableEmbedding
  set c := ENNReal.ofReal |(s ^ Module.finrank ℝ (complex_vector_main_multivariable_approximation n))⁻¹|
  have is_unit_preserved_under_ring_map : Measure.map T volume = c • volume := by
    have : T = (fun x => z + x) ∘ (fun ζ => s • ζ) := rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul, (measurePreserving_add_left volume z).map_eq]
    exact (measurable_const_add z).aemeasurable
  have hpre : T ⁻¹' ball z s = ball 0 1 := by
    ext ζ
    simp only [T, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have hI : ∫⁻ ζ in ball (0 : complex_vector_main_multivariable_approximation n) 1, g (z + s • ζ) = c * ∫⁻ x in ball z s, g x := by
    rw [← hpre, ← hT.lintegral_map, ← hT.restrict_map, is_unit_preserved_under_ring_map, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  have hV : volume (ball (0 : complex_vector_main_multivariable_approximation n) 1) = c * volume (ball z s) := by
    rw [← hpre, ← hT.map_apply, is_unit_preserved_under_ring_map]
    rfl
  rw [hI, hV]
  ring

theorem mollified_laplacian_integral_bound {n : ℕ} {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : radial_mollifier ρ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (v : complex_vector_main_multivariable_approximation n → ℝ) (z : complex_vector_main_multivariable_approximation n) (s : ℝ), 0 < s →
      (∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) → (∀ x ∈ ball z s, 0 ≤ directional_second_deriv_sum v x) →
        ENNReal.ofReal (directional_second_deriv_sum (mollified_function_value ρ s v) z) * volume (ball z s) ≤
          C * ∫⁻ x in ball z s, ENNReal.ofReal (directional_second_deriv_sum v x) := by
  have h_teichmuller_mem : Continuous ρ := hρ.1.continuous
  have h_power_eq : HasCompactSupport ρ := mollifier_has_compact_support hρ
  obtain ⟨M, hM⟩ := h_teichmuller_mem.bounded_above_of_compact_support h_power_eq
  refine ⟨ENNReal.ofReal M * volume (ball (0 : complex_vector_main_multivariable_approximation n) 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, ?_⟩
  intro v z s hs boolean_component_weight pred_trace
  rw [mollification_commutes_with_second_derivative hρ hs boolean_component_weight]
  have hsupp : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ ball z s := by
    intro ζ hζ
    have h1 : ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1 := hρ.2.2.1 hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball_zero_iff] at h1
    nlinarith [norm_nonneg ζ]
  have opaque_X_property_from_group_data : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1 ∧ z + s • ζ ∈ ball z s := fun ζ hζ =>
    ⟨hρ.2.2.1 (subset_tsupport _ hζ), hsupp ζ (subset_tsupport _ hζ)⟩
  have hnn : ∀ ζ, 0 ≤ ρ ζ * directional_second_deriv_sum v (z + s • ζ) := by
    intro ζ
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · exact mul_nonneg (hρ.2.1 ζ) (pred_trace _ (opaque_X_property_from_group_data ζ hζ).2)
  have hcont : ContinuousOn (directional_second_deriv_sum v) (ball z s) := continuous_on_second_derivative isOpen_ball boolean_component_weight
  have hint : Integrable (fun ζ => ρ ζ * directional_second_deriv_sum v (z + s • ζ)) := by
    have := (continuous_smul_comp_translation h_teichmuller_mem isOpen_ball hcont hsupp).integrable_of_hasCompactSupport (μ := volume)
      (h_power_eq.smul_right (f' := fun ζ => directional_second_deriv_sum v (z + s • ζ)))
    simpa [smul_eq_mul] using this
  have cross_product_proportionality : ENNReal.ofReal (mollified_function_value ρ s (directional_second_deriv_sum v) z) ≤
      ENNReal.ofReal M * ∫⁻ ζ in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (directional_second_deriv_sum v (z + s • ζ)) := by
    rw [mollified_function_value, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun ζ => ?_
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · obtain ⟨h1, h2⟩ := opaque_X_property_from_group_data ζ hζ
      rw [indicator_of_mem h1]
      have omega1_relation : 0 ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ) |>.trans' (hρ.2.1 ζ)
      rw [← ENNReal.ofReal_mul omega1_relation]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (pred_trace _ h2))
      exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ)
  calc ENNReal.ofReal (mollified_function_value ρ s (directional_second_deriv_sum v) z) * volume (ball z s)
      ≤ ENNReal.ofReal M * (∫⁻ ζ in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (directional_second_deriv_sum v (z + s • ζ))) *
          volume (ball z s) := by gcongr
    _ = ENNReal.ofReal M * (volume (ball z s) *
          ∫⁻ ζ in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (directional_second_deriv_sum v (z + s • ζ))) := by ring
    _ = ENNReal.ofReal M * volume (ball (0 : complex_vector_main_multivariable_approximation n) 1) *
          ∫⁻ x in ball z s, ENNReal.ofReal (directional_second_deriv_sum v x) := by
      rw [ball_integral_scaling_identity (fun x => ENNReal.ofReal (directional_second_deriv_sum v x)) z hs]
      ring

end bounded_height_framework.main_multivariable_approximation.mollification_second_derivative

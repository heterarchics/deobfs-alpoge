import Proofs.viscosity_solution_equiv
import Proofs.scalar_mul_lintegral
import Proofs.subharmonic_kernel_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace bounded_height_framework.main_multivariable_approximation

private theorem exp_integral_bound (hL : second_derivative_axioms) (hG : circle_average_identities) (n : ℕ) :
    ∃ κ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : complex_vector_main_multivariable_approximation n → ℝ,
      (∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 3, ContDiffAt ℝ 2 u y ∧ (∀ w, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation u y w) ∧ u y ≤ 0) → -κ ≤ u 0 →
        ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (Real.exp (-u y)) ≤ C := by
  obtain ⟨κ, hκ, C₁, hC₁, hE⟩ := smooth_approximation_tools_2.subharmonic_jensen_bounds.subharmonic_kernel_bounds.subharmonic_exponential_integral_bound hL hG
  obtain ⟨K, hK, hD⟩ := smooth_approximation_tools_2.subharmonic_jensen_bounds.scalar_mul_lintegral_bound.exists_constant_lintegral_bound n
  refine ⟨κ, hκ, K * C₁, ENNReal.mul_ne_top hK hC₁, fun u hu hu0 => ?_⟩
  classical
  set F : complex_vector_main_multivariable_approximation n → ℝ≥0∞ := (ball (0 : complex_vector_main_multivariable_approximation n) 3).piecewise (fun y => ENNReal.ofReal (Real.exp (-u y))) 0
    with h_theta_zero_linear
  have hcont : ContinuousOn (fun y => ENNReal.ofReal (Real.exp (-u y))) (ball (0 : complex_vector_main_multivariable_approximation n) 3) := by
    intro y hy
    exact (ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuous_exp.continuousAt.comp (hu y hy).1.continuousAt.neg)).continuousWithinAt
  have h_measurable_2 : Measurable F :=
    ContinuousOn.measurable_piecewise hcont continuousOn_const measurableSet_ball
  have heq : ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (Real.exp (-u y)) =
      ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y := by
    refine setLIntegral_congr_fun measurableSet_ball (fun y hy => ?_)
    have : y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 3 := ball_subset_ball (by norm_num) hy
    rw [h_theta_zero_linear, Set.piecewise_eq_of_mem _ _ _ this]
  rw [heq]
  refine hD F C₁ h_measurable_2 (fun x hx => ?_)
  have hx2 : ‖x‖ < 2 := by simpa using hx
  have hmem : ∀ z : ℂ, ‖z‖ < 3 / 2 → z • x ∈ ball (0 : complex_vector_main_multivariable_approximation n) 3 := by
    intro z hz
    rw [mem_ball_zero_iff, norm_smul]
    nlinarith [norm_nonneg z, norm_nonneg x]
  have heq2 : ∫⁻ ζ in ball (0 : ℂ) 1, F (ζ • x) =
      ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (-(fun ζ : ℂ => u (ζ • x)) ζ)) := by
    refine setLIntegral_congr_fun measurableSet_ball (fun ζ hζ => ?_)
    have : ζ • x ∈ ball (0 : complex_vector_main_multivariable_approximation n) 3 := hmem ζ (by
      have := mem_ball_zero_iff.mp hζ; linarith)
    rw [h_theta_zero_linear, Set.piecewise_eq_of_mem _ _ _ this]
  rw [heq2]
  refine hE _ (fun z hz => ?_) (by simpa using hu0)
  have hz' : ‖z‖ < 3 / 2 := mem_ball_zero_iff.mp hz
  obtain ⟨h1, h2, h3⟩ := hu (z • x) (hmem z hz')
  have hg : HasFDerivAt (fun ζ : ℂ => ζ • x) ((ContinuousLinearMap.id ℂ ℂ).smulRight x) z :=
    (hasFDerivAt_id z).smul_const x
  refine ⟨?_, ?_, h3⟩
  · exact h1.comp z ((contDiff_id.smul contDiff_const).contDiffAt)
  · have := hL.2.1 ℂ (complex_vector_main_multivariable_approximation n) u (fun ζ : ℂ => ζ • x) z 1 h1 (analyticAt_id.smul analyticAt_const)
    have hf : fderiv ℂ (fun ζ : ℂ => ζ • x) z 1 = x := by
      rw [hg.fderiv]; simp
    rw [show (fun ζ : ℂ => u (ζ • x)) = u ∘ (fun ζ : ℂ => ζ • x) from rfl, this, hf]
    exact h2 x

theorem quadruple_implication_chain_b : subharmonic_jensen_bounds := by
  intro hL hG hS n
  obtain ⟨κ, hκ, C, hC, local_smoothness⟩ := exp_integral_bound hL hG n
  obtain ⟨⟨ρ, hρ⟩, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hS n
  refine ⟨κ, hκ, C.toNNReal, fun k hk transition_matrix_existence from_membership => ?_⟩
  obtain ⟨hconv, hsmooth⟩ := aeval_homogeneous_scaling_span_integrality_transcendence (ball 0 4) k ρ isOpen_ball hk hρ
  set s : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2) with hs
  have hs0 : ∀ j, 0 < s j := fun j => by positivity
  have hs1 : ∀ j, s j ≤ 1 / 2 := fun j => by
    simp only [hs]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hsub : ∀ j, ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 3, closedBall y (s j) ⊆ ball 0 4 := by
    intro j y hy z hz
    rw [mem_ball_zero_iff] at hy ⊢
    rw [mem_closedBall, dist_eq_norm] at hz
    have := hs1 j
    have : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by
      calc ‖z‖ = ‖y + (z - y)‖ := by rw [add_sub_cancel]
        _ ≤ ‖y‖ + ‖z - y‖ := norm_add_le _ _
    linarith
  have hbound : ∀ j, ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (Real.exp (-mollified_function_value ρ (s j) k y)) ≤ C := by
    intro j
    refine local_smoothness _ (fun y hy => ?_) ?_
    · obtain ⟨h1, -, h3⟩ := hsmooth (s j) (hs0 j) y (hsub j y hy)
      refine ⟨h1.of_le (by exact WithTop.coe_le_coe.mpr le_top), h3, ?_⟩
      refine integral_nonpos (fun ζ => ?_)
      by_cases hζ : ζ ∈ tsupport ρ
      · have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp (hρ.2.2.1 hζ)
        have opaque_X_property_from_group_data : y + s j • ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) 4 := by
          refine hsub j y hy ?_
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs0 j).le]
          nlinarith [hs0 j, norm_nonneg ζ]
        exact mul_nonpos_of_nonneg_of_nonpos (hρ.2.1 ζ) (transition_matrix_existence _ opaque_X_property_from_group_data)
      · rw [image_eq_zero_of_notMem_tsupport hζ, zero_mul]; rfl
    · exact from_membership.trans (hsmooth (s j) (hs0 j) 0 (hsub j 0 (mem_ball_self (by norm_num)))).2.1
  have hlim : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1, Tendsto (fun j => ENNReal.ofReal (Real.exp (-mollified_function_value ρ (s j) k y)))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-k y)))) := by
    intro y hy
    have h_y_in_ball : y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 4 := ball_subset_ball (by norm_num) hy
    have hst : Tendsto s atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs0⟩
      have h2 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr (fun j => ?_)
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      exact h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (((hconv y h_y_in_ball).comp hst).neg))
  have hmeas : ∀ j, AEMeasurable (fun y => ENNReal.ofReal (Real.exp (-mollified_function_value ρ (s j) k y)))
      (volume.restrict (ball (0 : complex_vector_main_multivariable_approximation n) 1)) := by
    intro j
    refine ContinuousOn.aemeasurable (fun y hy => ?_) measurableSet_ball
    have h1 := (hsmooth (s j) (hs0 j) y (hsub j y (ball_subset_ball (by norm_num) hy))).1
    exact (ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuous_exp.continuousAt.comp h1.continuousAt.neg)).continuousWithinAt
  have top_val_eq : top_val (ball 0 1) 1 k ≤ C := by
    unfold top_val
    calc ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal ((1 : complex_vector_main_multivariable_approximation n → ℝ) y * Real.exp (-k y))
        = ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, liminf (fun j => ENNReal.ofReal (Real.exp (-mollified_function_value ρ (s j) k y)))
            atTop := by
          refine setLIntegral_congr_fun measurableSet_ball (fun y hy => ?_)
          rw [(hlim y hy).liminf_eq, Pi.one_apply, one_mul]
      _ ≤ liminf (fun j => ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1,
            ENNReal.ofReal (Real.exp (-mollified_function_value ρ (s j) k y))) atTop := lintegral_liminf_le' hmeas
      _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  exact top_val_eq.trans_eq (ENNReal.coe_toNNReal hC).symm

end bounded_height_framework.main_multivariable_approximation

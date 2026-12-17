import Proofs.viscosity_solution_equiv

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

private lemma dual_basis_existence_main_multivariable_approximation {N k : ℕ} (B : Fin k → complex_vector_main_multivariable_approximation N)
    (hB : LinearIndependent ℂ B) :
    ∃ Λ : complex_vector_main_multivariable_approximation N →L[ℂ] (Fin k → ℂ), ∀ j, Λ (B j) = Pi.single j 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ B)
    (LinearMap.ker_eq_bot.mpr hB.fintypeLinearCombination_injective)
  refine ⟨LinearMap.toContinuousLinearMap g, fun j => ?_⟩
  have h := congrArg (fun h => h (Pi.single j (1 : ℂ))) hg
  simpa using h

private lemma continuous_linear_map_extensionality {n : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : complex_vector_main_multivariable_approximation n →L[ℂ] M} (h : ∀ j, f (standard_basis_vector_main_multivariable_approximation j) = g (standard_basis_vector_main_multivariable_approximation j)) : f = g := by
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℂ (Fin n)).ext fun j => ?_
  simpa [standard_basis_vector_main_multivariable_approximation] using h j

private lemma smooth_function_composition {N : ℕ} (ℓ : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ) (k : complex_vector_main_multivariable_approximation N → ℝ)
    (y₀ : complex_vector_main_multivariable_approximation N) (r : ℝ) (hk : ContDiff ℝ ∞ k) (hr : r < ‖y₀‖)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z, r < dist z y₀ → k z = 0) :
    smooth_scale_invariant fun y => k ((ℓ y)⁻¹ • y) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hℓ : ℓ y = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have h_y_pow_ne_zero : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set R := ‖y₀‖ + r with hR
      have h1 : ∀ᶠ z in 𝓝 y, ‖y‖ / 2 < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      have h2 : ∀ᶠ z in 𝓝 y, ‖ℓ z‖ * R < ‖y‖ / 2 := by
        refine ((continuous_norm.comp ℓ.continuous).mul continuous_const).continuousAt.eventually_lt
          continuousAt_const ?_
        simp [hℓ, h_y_pow_ne_zero]
      filter_upwards [h1, h2] with z coordinate_satisfies_H hz2
      apply house_zero_eq_zero_house_function_and_theta_polynomials
      by_cases hz : ℓ z = 0
      · simpa [hz, dist_eq_norm] using hr
      · have hpos : 0 < ‖ℓ z‖ := norm_pos_iff.mpr hz
        have h_det_norm_lower_bound : R < ‖(ℓ z)⁻¹ • z‖ := by
          rw [norm_smul, norm_inv, lt_inv_mul_iff₀ hpos]
          linarith
        have := norm_sub_norm_le ((ℓ z)⁻¹ • z) y₀
        rw [dist_eq_norm]
        linarith
    · have hp : ContDiffAt ℂ ∞ (fun y => (ℓ y)⁻¹ • y) y :=
        (ℓ.contDiff.contDiffAt.inv hℓ).smul contDiffAt_id
      exact hk.contDiffAt.comp y (hp.restrict_scalars ℝ)
  · refine congrArg k ?_
    by_cases hℓ : ℓ y = 0
    · simp [hℓ]
    · rw [map_smul, smul_eq_mul, smul_smul, mul_inv, mul_assoc, mul_comm (ℓ y)⁻¹ c, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]

theorem approximate_derivation_valuation_extension : main_implication_framework := by
  intro N n χ t₀ ψ hχ hB hψ
  obtain ⟨Λ, hΛ⟩ := dual_basis_existence_main_multivariable_approximation _ hB
  set fderiv_value := fderiv ℂ χ t₀
  set y₀ := χ t₀ with hy₀
  let ℓ : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp Λ
  let L : complex_vector_main_multivariable_approximation N →L[ℂ] complex_vector_main_multivariable_approximation n :=
    ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j.succ).comp Λ
  have ell_y0_eq_one : ℓ y₀ = 1 := by
    have := hΛ 0
    simp [analytic_jacobian_extension] at this
    simp [ℓ, y₀, this]
  have l_y_zero : L y₀ = 0 := by
    have := hΛ 0
    simp [analytic_jacobian_extension] at this
    ext j
    simp [L, y₀, this, Fin.succ_ne_zero]
  have h_coeff_bound_3 : ℓ.comp fderiv_value = 0 := by
    refine continuous_linear_map_extensionality fun j => ?_
    have := hΛ j.succ
    simp [analytic_jacobian_extension] at this
    simp [ℓ, fderiv_value, this, (Fin.succ_ne_zero j).symm]
  have log_ratio_nonneg : L.comp fderiv_value = ContinuousLinearMap.id ℂ _ := by
    refine continuous_linear_map_extensionality fun j => ?_
    have := hΛ j.succ
    simp [analytic_jacobian_extension, standard_basis_vector_main_multivariable_approximation] at this
    ext i
    simp [L, fderiv_value, standard_basis_vector_main_multivariable_approximation, this, Pi.single_apply]
  have chi_differentiable_at : HasFDerivAt χ fderiv_value t₀ := hχ.differentiableAt.hasFDerivAt
  set G : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n := fun t => (ℓ (χ t))⁻¹ • L (χ t)
  have h_continuous_on_5 : ContDiffAt ℂ ω G t₀ := by
    have has_compact_support : ContDiffAt ℂ ω χ t₀ := hχ.contDiffAt
    exact ((ℓ.contDiff.contDiffAt.comp t₀ has_compact_support).inv (by simpa [y₀] using ell_y0_eq_one.symm ▸ one_ne_zero)).smul
      (L.contDiff.contDiffAt.comp t₀ has_compact_support)
  have h_log_height_bound_6 : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ (complex_vector_main_multivariable_approximation n) : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation n)) t₀ := by
    have h1 : HasFDerivAt (fun t => ℓ (χ t)) (ℓ.comp fderiv_value) t₀ := ℓ.hasFDerivAt.comp t₀ chi_differentiable_at
    have h_coeff_eq_4 := (hasDerivAt_inv (show ℓ (χ t₀) ≠ 0 by simp [← hy₀, ell_y0_eq_one])).hasFDerivAt.comp t₀ h1
    have h2 : HasFDerivAt (fun t => L (χ t)) (L.comp fderiv_value) t₀ := L.hasFDerivAt.comp t₀ chi_differentiable_at
    refine (h_coeff_eq_4.smul h2).congr_fderiv ?_
    rw [h_coeff_bound_3, log_ratio_nonneg]
    simp [← hy₀, ell_y0_eq_one, l_y_zero]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set H := h_continuous_on_5.localInverse h_log_height_bound_6 hn
  have h_continuous_on : ContDiffAt ℂ ω H (G t₀) := h_continuous_on_5.to_localInverse h_log_height_bound_6 hn
  have hleft : ∀ᶠ t in 𝓝 t₀, H (G t) = t := (h_continuous_on_5.hasStrictFDerivAt' h_log_height_bound_6 hn).eventually_left_inverse
  have h_g_eq_ly : G t₀ = L y₀ := by simp [G, ← hy₀, ell_y0_eq_one]
  have left_inverse : H (G t₀) = t₀ := hleft.self_of_nhds
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z => ψ (H (L z))) z := by
    have h_exp_growth : Tendsto L (𝓝 y₀) (𝓝 (G t₀)) := by
      rw [h_g_eq_ly]; exact L.continuous.tendsto y₀
    have h_def_eq : Tendsto H (𝓝 (G t₀)) (𝓝 t₀) := by
      simpa [left_inverse] using h_continuous_on.continuousAt.tendsto
    have e1 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℂ ω H (L z) := h_exp_growth.eventually (h_continuous_on.eventually (by simp))
    have e2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ ψ (H (L z)) := h_exp_growth.eventually (h_def_eq.eventually hψ)
    filter_upwards [e1, e2] with z coordinate_satisfies_H hz2
    exact hz2.comp z (((coordinate_satisfies_H.of_le le_top).restrict_scalars ℝ).comp z (L.contDiff.contDiffAt.restrict_scalars ℝ))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp aeval_homogeneous_scaling_span_integrality_transcendence
  have h_norm_y0_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h => by simp [h] at ell_y0_eq_one
  set ρ := min (r₀ / 2) (‖y₀‖ / 2)
  have rho_pos : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have h_cont_diff : ρ ≤ ‖y₀‖ / 2 := min_le_right _ _
  let β : ContDiffBump y₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  let k : complex_vector_main_multivariable_approximation N → ℝ := fun z => β z * ψ (H (L z))
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z, ρ < dist z y₀ → k z = 0 := fun z hz => by
    simp [k, β.zero_of_le_dist (x := z) (by exact hz.le)]
  have hk : ContDiff ℝ ∞ k := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : dist z y₀ < r₀
    · exact β.contDiff.contDiffAt.mul (hball z hz)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hlt : ρ < dist z y₀ := by linarith [not_lt.mp hz]
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_id.dist continuous_const).continuousAt hlt] with w hw
      exact house_zero_eq_zero_house_function_and_theta_polynomials w hw
  refine ⟨fun y => k ((ℓ y)⁻¹ • y), smooth_function_composition ℓ k y₀ ρ hk (by linarith) house_zero_eq_zero_house_function_and_theta_polynomials, ?_⟩
  have has_compact_support := hχ.continuousAt
  have hpc : ContinuousAt (fun t => (ℓ (χ t))⁻¹ • χ t) t₀ :=
    ((ℓ.continuous.continuousAt.comp has_compact_support).inv₀ (by simp [← hy₀, ell_y0_eq_one])).smul has_compact_support
  have existence_special_eigenvector : Tendsto (fun t => (ℓ (χ t))⁻¹ • χ t) (𝓝 t₀) (𝓝 y₀) := by
    simpa [← hy₀, ell_y0_eq_one] using hpc.tendsto
  have opaque_X_property_from_group_data : ∀ᶠ t in 𝓝 t₀, (ℓ (χ t))⁻¹ • χ t ∈ closedBall y₀ (ρ / 2) :=
    existence_special_eigenvector.eventually (closedBall_mem_nhds y₀ (by linarith))
  filter_upwards [opaque_X_property_from_group_data, hleft] with t height_eq_one_when_in_ring height_of_pair_u_one
  have hL : L ((ℓ (χ t))⁻¹ • χ t) = G t := by simp [G]
  simp only [k]
  rw [β.one_of_mem_closedBall height_eq_one_when_in_ring, hL, height_of_pair_u_one, one_mul]

end bounded_height_framework.main_multivariable_approximation

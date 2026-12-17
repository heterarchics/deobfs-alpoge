module
public import Proofs.galois_descent_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

private theorem norm_sq_times_pos_real_bounds {x : ENNReal} {t : ℂ} (ht : t ≠ 0) (hx : 0 < x)
    (hx' : x < ⊤) : 0 < (‖t‖₊ : ENNReal) ^ 2 * x ∧ (‖t‖₊ : ENNReal) ^ 2 * x < ⊤ := by
  have ht' : (‖t‖₊ : ENNReal) ≠ 0 := by simpa using ht
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 ht') hx.ne', ENNReal.mul_lt_top ?_ hx'⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem scalar_preservation_prerequisites_instance : scalar_preservation_height_conjunction := by
  intro h_bounded_4 h_density_property h_intro_var_7 h_range_membership h_zero_monomial h_log_inequality g
  obtain ⟨M₀, h_continuous_bound, h_min_image⟩ := h_bounded_4 g
  refine ⟨M₀, h_continuous_bound, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ m m' a ha group_convolution_form hreg s
  obtain ⟨τ', σ, ε, cone_satisfaction_2⟩ := h_min_image M hM hdvd τ hτ L i y hy hζ h_ih_result_6 F ρ hρ s
  obtain ⟨hS, hε, existence_of_differentiable_determinant_function, -, -, hsep⟩ := id cone_satisfaction_2
  have h0 : ρ (X (zero_cocycle hM)) ≠ 0 := by
    intro h
    apply h_zero_monomial g M hM L i τ hτ
    rw [← hρ]
    exact RingHom.mem_ker.2 h
  obtain ⟨c', hc'⟩ := h_range_membership g M hM L F ρ s τ' σ ε m' hS hε existence_of_differentiable_determinant_function hsep hreg
  have hdm := h_density_property g M hM L F ρ s τ' σ ε m m' (algebraMap L _ a) hS hε existence_of_differentiable_determinant_function group_convolution_form
  have hra := h_intro_var_7 g M L F ρ s τ' σ ε hS hε existence_of_differentiable_determinant_function a
  have hm : ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z = s a * c' := by
    filter_upwards [hdm, hra, hc'] with z h1 h2 h3
    rw [h1, h3, ← h2]
    rfl
  have e1 := h_log_inequality g M hM L F ρ s τ' σ ε m' c' cone_satisfaction_2 h0 hc'
  have e2 := h_log_inequality g M hM L F ρ s τ' σ ε m (s a * c') cone_satisfaction_2 h0 hm
  obtain ⟨hpos, hlt⟩ := hreg s
  rw [e1] at hpos hlt
  have hsa : s a ≠ 0 := (map_ne_zero s).2 ha
  rw [e2, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc]
  exact norm_sq_times_pos_real_bounds hsa hpos hlt

end bounded_height_framework_2.gaussian_theta_transformations

module
public import Proofs.galois_descent_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

theorem height_equality_from_proportionality_main : height_equality_from_proportionality_conjunction := by
  intro h_bounded_4 hMul h_intro_var_7 h_range_membership h_zero_monomial h_log_inequality g
  obtain ⟨M₀, h_continuous_bound, h_m_zero⟩ := h_bounded_4 g
  refine ⟨M₀, h_continuous_bound, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hcone m m' hreg h_c_prime_4 s
  obtain ⟨τ', σ, ε, hp⟩ := h_m_zero M hM hdvd τ hτ L i y hy hζ h_ih_result_6 F ρ hcone s
  obtain ⟨hτ', hε, existence_of_differentiable_determinant_function, -, -, hsep⟩ := id hp
  have h_log_height_nonneg_4 : ρ (X (zero_cocycle hM)) ≠ 0 := by
    intro h
    apply h_zero_monomial g M hM L i τ hτ
    unfold kernel_equals_evaluation_ideal at hcone
    rw [← hcone]
    exact RingHom.mem_ker.mpr h
  obtain ⟨c', hc'⟩ := h_range_membership g M hM L F ρ s τ' σ ε m' hτ' hε existence_of_differentiable_determinant_function hsep hreg
  have group_convolution_form : m.eval_2 = (1 : intermediate_field_from_ratio hM ρ) • m'.eval_2 := by
    rw [one_smul]
    exact h_c_prime_4
  have hd := hMul g M hM L F ρ s τ' σ ε m m' 1 hτ' hε existence_of_differentiable_determinant_function group_convolution_form
  have h1 := h_intro_var_7 g M L F ρ s τ' σ ε hτ' hε existence_of_differentiable_determinant_function 1
  have hc : ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z = c' := by
    filter_upwards [hd, h1, hc'] with z hz h_relation_section hcz
    have house_one_le_one_house_function_and_theta_polynomials : ((1 : intermediate_field_from_ratio hM ρ) : F) = algebraMap L F 1 := by simp
    rw [hz, hcz, house_one_le_one_house_function_and_theta_polynomials, h_relation_section, map_one, one_mul]
  rw [h_log_inequality g M hM L F ρ s τ' σ ε m c' hp h_log_height_nonneg_4 hc, h_log_inequality g M hM L F ρ s τ' σ ε m' c' hp h_log_height_nonneg_4 hc']

end bounded_height_framework_2.gaussian_theta_transformations

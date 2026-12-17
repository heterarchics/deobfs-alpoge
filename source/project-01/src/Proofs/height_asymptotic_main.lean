module

public import Proofs.smooth_adelic_approximation
import Proofs.gaussian_theta_summability_4
import Proofs.gaussian_summability_theta_4
import Proofs.meromorphic_integral_bound
import Proofs.twisted_poly_evaluation_2
import Proofs.real_complex_lattice_map
import Proofs.transcendence_omega_basis
import Proofs.twisted_poly_eval_kernel
import Proofs.gauss_summability_theta
import Proofs.sup_norm_height_inequality
import Proofs.gaussian_theta_evaluation_3
import Proofs.height_field_extension
import Proofs.tensor_lift_injectivity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module Height height_discriminant_degree_bounds
open scoped Nat

private theorem height_bound_for_algebraic_point (h_transfer_11 : height_one_spectrum_transfer) (h_integrality_bounds : integrality_norm_valuation_bounds)
    {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (h_last_component_16 : lower_bound_on_supremum g M b₀)
    (h_range_membership : range_membership_from_ae_constancy g M hM) (algebraic_input : algebraic_independence_rank_property g M hM δ)
    (h_last_5 : injectivity_property_holds g M hM) (hAlg : algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L) (hy : proportional_to_embedding i (theta_series_zero_linear_term M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (h_ih_result_6 : ideal_base_change_property L i τ M)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (hnorm : periodicity_and_measure_condition hM ρ y N₁)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (hm : m.analytic_extension_into_cone) (h_nonzero_conductor : nonzero_conductor_element m) :
    height_bound_property_smooth_frame_approximation_height_bounds m (2 * logHeight y / finrank ℚ L + Real.log ((N₁ * δ ! ^ (6 * g) : ℕ) : ℝ) -
      Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀)) := by
  have nonvanishing_period := nonvanishing_of_period_matrix_gaussian_theta_transformations_3
  have h_mult_jacobian := multiplicativity_of_twisted_jacobian_determinant
  have analytic_chain_constant := analytic_chain_implies_constant holomorphic_division_lemma_result_gaussian_theta_transformations
    meromorphic_representation_with_periodicity_gaussian_theta_transformations_3
  have transcendence_main := main_result_transcendence_omega
  have jacobian_det_bound := constant_twisted_jacobian_determinant_bound
  have main_result_ref := main_result_33
  have h_log_inequality := log_inequality_from_height_bound_proof
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨infinite_place_coefficient_data, h_second_component_14⟩ := hy
    have h0 : ∀ c, theta_series_zero_linear_term M τ c = 0 := fun c => by
      have := congrFun h_second_component_14 c
      simpa using this
    have h := h_last_component_16 τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have h_log_height_nonneg_4 : ρ (X (zero_cocycle hM)) ≠ 0 := by
    intro h0
    have hmem : X (zero_cocycle hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = extended_vanishing_ideal L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := nonvanishing_period g M τ hτ (zero_cocycle hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have h_forall_2 : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M}
      {ε : derivation_rank_kernel_structure g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * theta_series_zero_linear_term M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ h_nonneg_expression
    have h0 : ∀ c, theta_series_zero_linear_term M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [h_nonneg_expression, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := h_last_component_16 τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have h_two_pi_i_ne_zero_2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, existence_of_differentiable_determinant_function, hκ, h_diff_determinant⟩ := hs i
  obtain ⟨a, ha, group_convolution_form⟩ := transcendence_main h_mult_jacobian analytic_chain_constant g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε existence_of_differentiable_determinant_function
    (h_last_5 τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε existence_of_differentiable_determinant_function)
    (h_range_membership τ hτ L i y hy hζ h_ih_result_6 F ρ hρ i τ' σ ε hτ' hε existence_of_differentiable_determinant_function)
    (mul_ne_zero (pow_ne_zero _ (h_forall_2 hτ' hε hκ)) (pow_ne_zero _ h_two_pi_i_ne_zero_2)) h_diff_determinant hm
  have hN : 0 < N₁ * δ ! ^ (6 * g) := Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt b₀ :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  have h_main_estimate := h_transfer_11 g M hM L y F ρ m m₀ a N₁ δ h_log_height_nonneg_4 hy0 hN₁ hBI
    (algebraic_input τ hτ L i y hy F ρ hρ) group_convolution_form (hAlg τ hτ L i y hy h_ih_result_6 hζ F ρ hρ)
  refine h_integrality_bounds g L (intermediate_field_from_ratio hM ρ) (derivation_rank_kernel_structure g M) m y a (N₁ * δ ! ^ (6 * g)) _
    hy0 ha hN hb hm h_nonzero_conductor h_main_estimate fun s => ?_
  obtain ⟨τ', σ, ε, κ, hτ', hε, existence_of_differentiable_determinant_function, hκ, h_diff_determinant⟩ := hs s
  have h1 := h_mult_jacobian g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε existence_of_differentiable_determinant_function group_convolution_form
  have h2 := main_result_ref g M L F ρ s τ' σ ε hτ' hε existence_of_differentiable_determinant_function a
  have hc : ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    filter_upwards [h1, h2, h_diff_determinant] with z e1 e2 phi_preserves_sum_condition
    rw [e1, phi_preserves_sum_condition]
    change twisted_rational_eval s τ' σ ε ρ (algebraMap L F a) z * _ = _
    rw [e2]
    ring
  have hle := jacobian_det_bound g M hM L F ρ s τ' σ ε m _ hτ' hε existence_of_differentiable_determinant_function
    (h_last_5 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε existence_of_differentiable_determinant_function) hc
  have hr := h_log_inequality g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (h_last_component_16 τ' hτ') (hm s).2.ne hle
  linarith

public theorem main_theorem_smooth_frame_approximation_height_bounds : asymptotic_log_counting_bound_with_factorial_correction := by
  intro h_transfer_11 h_integrality_bounds h_intro_40 L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g),
    fun M hM h_extra_80 τ hτ K _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ m hm h_nonzero_conductor => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans h_extra_80
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans h_extra_80
  obtain ⟨hN₁, hb₀, h_remainder_31, h_last_component_16, h_range_membership, algebraic_input, h_last_5⟩ := h₁ M hM hdvd
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, cubic_diophantine_bound_for_helper_fn⟩ := h_remainder_31 τ hτ K i y hy hζ h_ih_result_6
  have hclosed := hAlg g M hM hrel τ hτ K i y hy h_ih_result_6 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, ψ, h_psi_prop_3, h_comp_condition, hcomp⟩ :=
    main_result_111 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ h_ih_result_6 hclosed
  obtain ⟨m', hypothesis_name, hcoeff, gauss_theta_result⟩ := main_result_gaussian_theta_transformations_25 g K K₁ _ _ ψ hcomp m
  have hm' : m'.analytic_extension_into_cone := fun s => by
    rw [gauss_theta_result s]
    exact hm _
  obtain ⟨hiff, h_equiv⟩ := h_intro_40 g K K₁ _ _ ψ m m' hcomp hypothesis_name hcoeff gauss_theta_result
  have hy₁ : proportional_to_embedding i₁ (theta_series_zero_linear_term M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  have key := height_bound_for_algebraic_point h_transfer_11 h_integrality_bounds hM hN₁ hb₀ h_last_component_16 h_range_membership algebraic_input h_last_5
    (hAlg g M hM hrel) τ hτ K₁ i₁ _ hy₁ hζ₁ h_comp_condition F₁ ρ₁ h_psi_prop_3 (cubic_diophantine_bound_for_helper_fn F₁ ρ₁ h_psi_prop_3) m' hm'
    (hiff.mpr h_nonzero_conductor)
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hn : (0 : ℝ) < finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 2 * logHeight (algebraMap K K₁ ∘ y) / finrank ℚ K₁ +
      Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) =
      2 * logHeight y / finrank ℚ K + (Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))) := by
    rw [log_height_scales_by_finrank_assertion K K₁ _ y, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    field_simp
    ring
  exact h_equiv _ (hH ▸ key)

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

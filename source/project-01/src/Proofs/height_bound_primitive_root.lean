module

public import Proofs.galois_degree_discriminant_bound
import Proofs.gaussian_theta_summability_4
import Proofs.gaussian_summability_theta_4
import Proofs.meromorphic_integral_bound
import Proofs.twisted_poly_evaluation_2
import Proofs.real_complex_lattice_map
import Proofs.transcendence_omega_basis
import Proofs.valuation_subring_characterization
import Proofs.transcendence_basis_ext
import Proofs.dvr_valuation_extension
import Proofs.dvr_ring_isomorphism
import Proofs.derivation_extension_bound
import Proofs.galois_valuation_descent
import Proofs.valuation_subring_uniqueness_2
import Proofs.dvr_comap_valuation
import Proofs.valuation_henselian_ring
import Proofs.valuation_derivation_extension
import Proofs.valuation_subring_norm_membership
import Proofs.unramified_monogenic_generator
import Proofs.primitive_element_prime_degree
import Proofs.dual_derivations_valuation_2
import Proofs.valuation_kahler_compatible
import Proofs.kaehler_exterior_power
import Proofs.gaussian_theta_valuation
import Proofs.base_lift_height_bound
import Proofs.twisted_poly_eval_kernel
import Proofs.gauss_summability_theta
import Proofs.sup_norm_height_inequality
import Proofs.gaussian_theta_height_decomposition
import Proofs.gaussian_theta_evaluation_3
import Proofs.height_field_extension
import Proofs.height_lower_bound_lifts
import Proofs.tensor_lift_injectivity
import Proofs.embedding_degree_scaling
import Proofs.local_height_bounds
import Proofs.ramification_fundamental_identity_2
import Proofs.gaussian_theta_height_bound_3
import Proofs.abelian_surface_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module height_discriminant_degree_bounds

private theorem height_bound_for_primitive_root_extension {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (h_last_component_16 : lower_bound_on_supremum g M b₀)
    (h_range_membership : range_membership_from_ae_constancy g M hM) (algebraic_input : algebraic_independence_rank_property g M hM δ)
    (h_last_5 : injectivity_property_holds g M hM) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
        proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ideal_base_change_property L i τ M →
        ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
          kernel_equals_evaluation_ideal L i τ M F ρ → periodicity_and_measure_condition hM ρ y N₁ →
          ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
            y ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧
              (∀ w : HeightOneSpectrum (𝓞 L),
                ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                  Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) : ℝ) :
                    EReal) ≤ m.global_height_at_place w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) +
                Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) : ℝ) : EReal) ≤
                  ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) := by
  have nonvanishing_period := nonvanishing_of_period_matrix_gaussian_theta_transformations_3
  have h_mult_jacobian := multiplicativity_of_twisted_jacobian_determinant
  have analytic_chain_constant := analytic_chain_implies_constant holomorphic_division_lemma_result_gaussian_theta_transformations
    meromorphic_representation_with_periodicity_gaussian_theta_transformations_3
  have transcendence_main := main_result_transcendence_omega
  have hGE := valuation_subring_extension_property_holds
  have h_intro_var_62 := transcendence_basis_extension_main_gaussian_theta_transformations
  have gaussian_theta_derivation := derives_gaussian_theta_transformations_2 main_derivation_extension_result
    strong_derivation_ext_implies_weak_gaussian_theta_transformations_3 derivation_extension_implies_main
    valuation_contradiction_for_unit_root_gaussian_theta_transformations_2 contradiction_implies_uniqueness_instance
    discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_3 valuation_uniqueness_instance
    tower_from_dvr_propagation_result valuation_uniqueness_implies_norm_membership
    main_result_gaussian_theta_transformations_13 valuation_separation_property_theorem derivation_bound_implies_kahler_bound_gaussian_theta_transformations_3
  have h_prop_4 := height_compatibility_under_extension_gaussian_theta_transformations_3
  have scalar_prop := scalar_proportionality_preserved_under_base_change
  have chain_finite := base_change_chain_to_finite_place_holds
  have const_fn_bound := base_result
  have jacobian_det_bound := constant_twisted_jacobian_determinant_bound
  have main_result_ref := main_result_33
  have h_log_inequality := log_inequality_from_height_bound_proof
  intro τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ hnorm m hm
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
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := chain_finite hGE h_intro_var_62 gaussian_theta_derivation h_prop_4 scalar_prop g M hM L y F ρ m m₀ a N₁ δ h_log_height_nonneg_4 hy0 ha hN₁ hBI
      (algebraic_input τ hτ L i y hy F ρ hρ) group_convolution_form w
    apply const_fn_bound g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj h_covering_5
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj h_covering_5
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, existence_of_differentiable_determinant_function, hκ, h_diff_determinant⟩ := hs s
    have h1 := h_mult_jacobian g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε existence_of_differentiable_determinant_function group_convolution_form
    have h2 := main_result_ref g M L F ρ s τ' σ ε hτ' hε existence_of_differentiable_determinant_function a
    have hc : ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z =
        s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, h_diff_determinant] with z e1 e2 phi_preserves_sum_condition
      rw [e1, phi_preserves_sum_condition]
      change twisted_rational_eval s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := jacobian_det_bound g M hM L F ρ s τ' σ ε m _ hτ' hε existence_of_differentiable_determinant_function
      (h_last_5 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε existence_of_differentiable_determinant_function) hc
    have hr := h_log_inequality g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (h_last_component_16 τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem combined_height_bound_main_result : combined_height_bound_height_discriminant_degree_bounds := by
  intro L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g), fun M hM h_extra_80 d => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans h_extra_80
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans h_extra_80
  obtain ⟨hN₁, hb₀, h_remainder_31, h_last_component_16, h_range_membership, algebraic_input, h_last_5⟩ := h₁ M hM hdvd
  have hloc := height_bound_for_primitive_root_extension hM hN₁ hb₀ h_last_component_16 h_range_membership algebraic_input h_last_5
  have hN : 0 < N g M * (δ g M).factorial ^ (4 * g) :=
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  intro τ hτ K _ _ i y hd hy hζ h_ih_result_6 F _ _ ρ hρ m hm
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, cubic_diophantine_bound_for_helper_fn⟩ := h_remainder_31 τ hτ K i y hy hζ h_ih_result_6
  have hclosed : ∀ k : intermediate_field_from_ratio hM ρ, IsAlgebraic K k →
      k ∈ Set.range (algebraMap K (intermediate_field_from_ratio hM ρ)) :=
    hAlg g M hM hrel τ hτ K i y hy h_ih_result_6 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_psi_prop_3, h_comp_condition, hcomp⟩ :=
    main_result_111 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ h_ih_result_6 hclosed
  obtain ⟨m', hm', hle⟩ := height_lower_bound_from_lifting_and_scaling height_lower_bound_main_result_gaussian_theta_transformations
    main_result_gaussian_theta_transformations_25 embedding_sum_scaling_holds
    (height_bound_under_morphism_from_scaling local_factor_scaling_theorem height_one_spectrum_fundamental_identity_gaussian_theta_transformations)
    g K K₁ (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : proportional_to_embedding i₁ (theta_series_zero_linear_term M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, gauss_theta_result⟩ :=
    hloc τ hτ K₁ i₁ _ hy₁ hζ₁ h_comp_condition F₁ ρ₁ h_psi_prop_3 (cubic_diophantine_bound_for_helper_fn F₁ ρ₁ h_psi_prop_3) m' hm'
  have key := height_bound_main_theorem_gaussian_theta_transformations g K₁ _ m' (derivation_rank_kernel_structure g M) _ a _ _ hy0 ha hN hb
    hfin gauss_theta_result
  rw [log_height_scales_by_finrank_assertion K K₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_aux_3 : (Module.finrank ℚ K₁ : ℝ) = d * Module.finrank K K₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    ring
  apply erreal_mul_le_cancel hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_aux_3, counting_error_term]
  ring

end bounded_height_framework_2.gaussian_theta_transformations

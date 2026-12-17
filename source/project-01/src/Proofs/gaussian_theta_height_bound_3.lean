module
public import Proofs.shifted_box_lattice_injectivity
public import Proofs.derivation_valuation_tower_bound
public import Proofs.derivation_valuation_norm_criterion
public import Proofs.derivation_valuation_bound_3
public import Proofs.valuation_separation
public import Proofs.ramification_valuation_property
public import Proofs.kahler_differential_nonvanishing
public import Proofs.abelian_height_morphism
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module

theorem height_bound_with_primitive_root_gaussian_theta_transformations_2 (hIn : main_existence_statement_gaussian_theta_transformations_4) (nonvanishing_period : nonvanishing_of_period_matrix_gaussian_theta_transformations_2)
    (h_mult_jacobian : multiplicativity_of) (analytic_chain_constant : nondegenerate_implies_constant)
    (transcendence_main : algebraic_chain_to_proportionality) (hGE : valuation_subring_extension_property_gaussian_theta_transformations) (h_intro_var_62 : transcendence_basis_extension_property_gaussian_theta_transformations)
    (gaussian_theta_derivation : kahler_differential_integrality_bound) (h_prop_4 : height_compatibility_under_extension_gaussian_theta_transformations_2) (scalar_prop : scalar_compat_under_base_change)
    (chain_finite : base_change_chain_to_finite_place) (const_fn_bound : local_height_lower_bound_via_extension) (jacobian_det_bound : constant_function_bound)
    (main_result_ref : kernel_determines_evaluation) (h_log_inequality : log_inequality_from_height_bound) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
      field_extension_degree_bound_gaussian_theta_transformations g M hM N₁ ∧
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
                  Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.global_height_at_place w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hIn g
  refine ⟨M₁, hM₁, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, δ, b₀, hN₁, hb₀, h_remainder_31, h_last_component_16, h_range_membership, algebraic_input, h_last_5⟩ := h₁ M hM hdvd
  refine ⟨N₁ * δ.factorial ^ (4 * g), (2 * Real.pi) ^ g * Real.sqrt b₀, N₁,
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos δ) _),
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀), h_remainder_31,
    fun τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ hnorm m hm => ?_⟩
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
    have hc : ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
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

theorem derives_gaussian_theta_transformations_2 (h_derivation_ext : derivation_extension_with_discrete_and_henselian)
    (h_strong_ext_implies : strong_derivation_ext_implies_weak_gaussian_theta_transformations_2) (h_main_5 : derivation_ext_implies_main)
    (h_contradiction_3 : valuation_contradiction_for_unit_root_gaussian_theta_transformations_3) (h_uniqueness : contradiction_implies_uniqueness)
    (h_val_preserved : discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_2) (h_henselian_preservation : valuation_uniqueness_implies_henselian_preservation)
    (h_tower_propagation : tower_from_dvr_propagation) (main_step_one_2 : main_step_one)
    (main_hypotheses : main_implication_hypotheses_gaussian_theta_transformations) (h_val_sep : valuation_separation_property_gaussian_theta_transformations)
    (gaussian_theta_derivation : derivation_bound_implies_kahler_bound_gaussian_theta_transformations_2) : kahler_differential_integrality_bound :=
  have hU : valuation_uniqueness_over_algebraic_extension := h_uniqueness h_contradiction_3
  gaussian_theta_derivation (full_derivation_bound_proved (h_main_5 (h_strong_ext_implies h_derivation_ext))
    (h_tower_propagation (discrete_and_henselian_implication h_val_preserved (h_henselian_preservation hU)))
    (main_theorem_gaussian_theta_transformations_4 (main_step_one_2 hU)
      (ramification_property_implies_conclusion (main_hypotheses hU h_val_preserved (h_henselian_preservation hU)))) (main_implication_backward_proof (property_implication_chain_conclusion h_val_sep hU)))

theorem derives_gaussian_theta_transformations_3 (hIn : main_existence_statement_gaussian_theta_transformations_4) (nonvanishing_period : nonvanishing_of_period_matrix_gaussian_theta_transformations_2)
    (h_mult_jacobian : multiplicativity_of) (subharmonic_implication : holomorphic_division_lemma_gaussian_theta_transformations)
    (h_meromorphic_periodic : meromorphic_representation_with_periodicity_gaussian_theta_transformations_2) (analytic_chain_constant : analytic_chain_to_constant)
    (transcendence_main : algebraic_chain_to_proportionality) (hGE : valuation_subring_extension_property_gaussian_theta_transformations) (h_intro_var_62 : transcendence_basis_extension_property_gaussian_theta_transformations)
    (h_val_bound_13 : kahler_differential_integrality_bound) (h_prop_4 : height_compatibility_under_extension_gaussian_theta_transformations_2)
    (scalar_prop : scalar_compat_under_base_change) (chain_finite : base_change_chain_to_finite_place) (const_fn_bound : local_height_lower_bound_via_extension)
    (jacobian_det_bound : constant_function_bound) (main_result_ref : kernel_determines_evaluation) (h_log_inequality : log_inequality_from_height_bound) :
    main_height_bound_theorem_gaussian_theta_transformations_2 := by
  intro g
  obtain ⟨M₀, h_continuous_bound, h⟩ := height_bound_with_primitive_root_gaussian_theta_transformations_2 hIn nonvanishing_period h_mult_jacobian (analytic_chain_constant subharmonic_implication h_meromorphic_periodic) transcendence_main hGE h_intro_var_62
    h_val_bound_13 h_prop_4 scalar_prop chain_finite const_fn_bound jacobian_det_bound main_result_ref h_log_inequality g
  refine ⟨M₀, h_continuous_bound, fun M hM hdvd => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, -, hloc⟩ := h M hM hdvd
  refine ⟨N, b, N₁, hN, hb, fun τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, gauss_theta_result⟩ := hloc τ hτ L i y hy hζ h_ih_result_6 F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin, gauss_theta_result⟩

theorem erreal_mul_le_cancel {c r : ℝ} {x : EReal} (hc : 0 < c)
    (h : (c : EReal) * x ≤ ((c * r : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hc] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hc)

theorem main_result_13 (hIn : main_existence_statement_gaussian_theta_transformations_4) (nonvanishing_period : nonvanishing_of_period_matrix_gaussian_theta_transformations_2)
    (h_mult_jacobian : multiplicativity_of) (subharmonic_implication : holomorphic_division_lemma_gaussian_theta_transformations)
    (h_meromorphic_periodic : meromorphic_representation_with_periodicity_gaussian_theta_transformations_2) (analytic_chain_constant : analytic_chain_to_constant)
    (transcendence_main : algebraic_chain_to_proportionality) (hGE : valuation_subring_extension_property_gaussian_theta_transformations) (h_intro_var_62 : transcendence_basis_extension_property_gaussian_theta_transformations)
    (h_val_bound_13 : kahler_differential_integrality_bound) (h_prop_4 : height_compatibility_under_extension_gaussian_theta_transformations_2)
    (scalar_prop : scalar_compat_under_base_change) (chain_finite : base_change_chain_to_finite_place) (const_fn_bound : local_height_lower_bound_via_extension)
    (jacobian_det_bound : constant_function_bound) (main_result_ref : kernel_determines_evaluation) (h_log_inequality : log_inequality_from_height_bound)
    (h_intro_19 : height_bound_conjecture_gaussian_theta_transformations_2) (h_regularization : base_change_lift_of_conditions) (l_le_l_plus_kq : log_height_scaling_frame_height_scaling)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM)
    (hBC : height_lower_bound_lifting) : log_height_bound_conjecture_gaussian_theta_transformations := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := height_bound_with_primitive_root_gaussian_theta_transformations_2 hIn nonvanishing_period h_mult_jacobian (analytic_chain_constant subharmonic_implication h_meromorphic_periodic) transcendence_main hGE h_intro_var_62
    h_val_bound_13 h_prop_4 scalar_prop chain_finite const_fn_bound jacobian_det_bound main_result_ref h_log_inequality g
  refine ⟨M₁, hM₁, fun M hM hdvd d => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, h_remainder_31, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ h_ih_result_6 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, cubic_diophantine_bound_for_helper_fn⟩ := h_remainder_31 τ hτ L i y hy hζ h_ih_result_6
  have hclosed : ∀ k : intermediate_field_from_ratio hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediate_field_from_ratio hM ρ)) :=
    hAlg g M hM τ hτ L i y hy h_ih_result_6 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_psi_prop_3, h_comp_condition, hcomp⟩ := h_regularization g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_ih_result_6 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : proportional_to_embedding i₁ (theta_series_zero_linear_term M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, gauss_theta_result⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_comp_condition F₁ ρ₁ h_psi_prop_3 (cubic_diophantine_bound_for_helper_fn F₁ ρ₁ h_psi_prop_3) m' hm'
  have key := h_intro_19 g L₁ _ m' (derivation_rank_kernel_structure g M) _ a N b hy0 ha hN hb hfin gauss_theta_result
  rw [l_le_l_plus_kq L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_aux_3 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply erreal_mul_le_cancel hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_aux_3]
  ring

end bounded_height_framework_2.gaussian_theta_transformations

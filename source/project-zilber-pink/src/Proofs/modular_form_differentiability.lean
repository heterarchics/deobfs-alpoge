import Proofs.theta_root_of_unity
import Proofs.symplectic_vanishing
import Proofs.theta_series_analyticity_2
import Proofs.trivial_prop_theta_transformations
import Proofs.schur_complement_transform

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.extended_scheme_height_properties
open bounded_height_framework.gaussian_theta_transformations Matrix Complex MvPolynomial

variable {g : ℕ}

theorem valuation_basis_expansion_main : self_referential_property := by
  intro g
  obtain ⟨c, hc, h⟩ := trivial_prop_two_holds g
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, h1, h2, h3, h4⟩ := h τ hτ
  exact ⟨⟨γ, hγ⟩, (symplectic_action_well_definedness_instance g γ hγ τ hτ).2.1, h1,
    fun i j => (h2 i j).trans (min_le_left _ _), h3, h4⟩

theorem zero_locus_covering_property_holds : zero_locus_covering_property :=
  zero_locus_covering_property_from_nonzero_polynomial (nonzero_polynomial_in_ideal_from_symplectic_conditions symplectic_action_well_definedness_instance trivial_prop_two_holds)

theorem translation_symmetric_perturbation (τ : triplet_structure g) {Δ : triplet_structure g} (hΔ : Δ.IsSymm) (s : ℂ) :
    tau_deformation_by_basis τ (s • matrix_to_symmetric_form Δ) = τ + s • Δ := by
  have := symmetric_form_involutive hΔ
  rw [matrix_from_symmetric_function] at this
  rw [tau_deformation_by_basis]
  conv_rhs => rw [← this, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_assoc]

theorem differentiable_at_zero_composition (M : ℕ) {τ : triplet_structure g} (hτ : symmetric_positive_definite_imag τ) (c : shift_pair g M) :
    DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) c) 0 := by
  obtain ⟨ε, hε, -, h⟩ := main_theta_local_analyticity g M τ hτ
  exact ((h c).contDiffAt (Metric.ball_mem_nhds _ hε)).differentiableAt one_ne_zero

theorem deriv_line_equals_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} (hF : DifferentiableAt ℂ F 0)
    (v : E) : deriv (fun s : ℂ => F (s • v)) 0 = fderiv ℂ F 0 v := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

section Level
variable {M : ℕ} [NeZero M]

theorem matrix_entry_differentiable_on_domain (i : separating_model_data g M) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => rational_theta_series M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ symm_implies g} := by
  intro τ₀ h₀
  have h1 : DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => matrix_to_symmetric_form (Matrix.of τ - Matrix.of τ₀)) τ₀ := by
    refine differentiableAt_pi.2 fun p => ?_
    by_cases hp : p.1.1 = p.1.2
    · simp only [matrix_to_symmetric_form, if_pos hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
    · simp only [matrix_to_symmetric_form, if_neg hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
  have h2 : DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis (Matrix.of τ₀) t) (prod_pow_units i))
      (matrix_to_symmetric_form (Matrix.of τ₀ - Matrix.of τ₀)) := by
    have : matrix_to_symmetric_form (Matrix.of τ₀ - Matrix.of τ₀) = 0 := by
      ext p; simp [matrix_to_symmetric_form]
    rw [this]; exact differentiable_at_zero_composition M h₀ _
  have e : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ symm_implies g}, rational_theta_series M (Matrix.of τ) i = alternating_bilinear_form_siegel_parabolic_covering i *
      theta_series_zero_linear_term M (tau_deformation_by_basis (Matrix.of τ₀) (matrix_to_symmetric_form (Matrix.of τ - Matrix.of τ₀))) (prod_pow_units i) := by
    intro τ hτ
    have := translation_symmetric_perturbation (Matrix.of τ₀) (hτ.1.sub h₀.1) 1
    rw [one_smul, one_smul, add_sub_cancel] at this
    rw [this, coefficient_sum_formula]
  exact ((h2.comp τ₀ h1).const_mul (alternating_bilinear_form_siegel_parabolic_covering i)).differentiableWithinAt.congr e (e τ₀ h₀)

theorem exists_permutation_root_of_unity (h2 : 2 ∣ M) (γ : multiplicative_submultiplicative g) : ∃ (π : separating_model_data g M ≃ separating_model_data g M) (ζ : separating_model_data g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ (∀ T ∈ all_valid_partitions_finset g M, T.map π.toEmbedding ∈ all_valid_partitions_finset g M) ∧ ∀ τ ∈ symm_implies g, ∃ s : ℂ,
      s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
        ∀ i, rational_theta_series M (multiplicative_action_instance γ.1 τ) (π i) = s * ζ i * rational_theta_series M τ i := by
  obtain ⟨σ, ζ, hζ, hT, h⟩ := theta_transformation_law_from_symplectic_well_definedness symplectic_action_well_definedness_instance g M h2
    (Nat.pos_of_ne_zero (NeZero.ne M)) γ.1 γ.2
  refine ⟨(prod_pow_units.trans σ.symm).trans prod_pow_units.symm, fun i => alternating_bilinear_form_siegel_parabolic_covering (prod_pow_units.symm (σ.symm (prod_pow_units i))) * ζ (σ.symm (prod_pow_units i)) / alternating_bilinear_form_siegel_parabolic_covering i,
    fun i => by rw [div_pow, mul_pow, exp_power_identity, exp_power_identity, hζ]; simp, fun T hT' => ?_, fun τ hτ => ?_⟩
  · have hb := ((Set.toFinite {T : Finset (shift_pair g M) | good_finset_gaussian_theta_transformations M T}).injOn_iff_bijOn_of_mapsTo
      (f := Finset.map σ.toEmbedding) fun T h => hT T h).1 (Finset.map_injective _).injOn
    obtain ⟨T', h1, e⟩ := hb.2.2 ((finset_property_equiv_transfer T).1 (membership_iff_valid_partition.1 hT'))
    have e' : T.map ((prod_pow_units.trans σ.symm).trans prod_pow_units.symm).toEmbedding = T'.map prod_pow_units.symm.toEmbedding := by
      ext c
      have := Finset.ext_iff.1 e (σ (prod_pow_units c))
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact this.symm
    rw [e']
    exact membership_iff_valid_partition.2 (finset_property_inverse_transfer T' h1).1
  · obtain ⟨s, hs, e⟩ := h τ hτ
    refine ⟨s, ?_, fun i => ?_⟩
    · rw [show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul, hs]; rfl
    · have := e (σ.symm (prod_pow_units i))
      rw [σ.apply_symm_apply] at this
      have ho := frame_nonzero i
      rw [coefficient_sum_formula, coefficient_sum_formula]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [show multiplicative_action_instance γ.1 τ = fractional_linear_transformation γ.1 τ from rfl, this]
      field_simp

theorem exists_nonvanishing_product_subset (h4 : 4 ∣ M) (τ : triplet_structure g) (hτ : τ ∈ symm_implies g) : ∃ T ∈ all_valid_partitions_finset g M, ∏ i ∈ T, rational_theta_series M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := nonvanishing_on_divisible_level_holds g M (Nat.pos_of_ne_zero (NeZero.ne M)) h4 τ hτ
  refine ⟨_, membership_iff_valid_partition.2 (finset_property_inverse_transfer T hT).1, ?_⟩
  rw [prod_eq, (finset_property_inverse_transfer T hT).2, dft_of_gauss_sum]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => frame_nonzero i) h

theorem symmetric_delta_vanishing (left_kernel_of_one_minus_eps : ∀ τ : triplet_structure g, symmetric_positive_definite_imag τ → ∃ f : Frame g M, extended_frame_determinant M τ f ≠ 0) (τ : triplet_structure g)
    (hτ : τ ∈ symm_implies g) (Δ : triplet_structure g) (s : ℂ) (hΔ : Δ.IsSymm)
    (h : ∀ i, deriv (fun t : ℂ => rational_theta_series M (τ + t • Δ) i) 0 = s * rational_theta_series M τ i) : Δ = 0 := by
  classical
  obtain ⟨f, hf⟩ := left_kernel_of_one_minus_eps τ hτ
  have key : ∀ c : shift_pair g M, theta_series_zero_linear_term M τ c * -s +
      ∑ p, theta_derivative_in_modular_direction M τ c p * (2 * Real.pi * I * matrix_to_symmetric_form Δ p) = 0 := by
    intro c
    obtain ⟨i, rfl⟩ := prod_pow_units.surjective c
    have h1 := h i
    simp only [coefficient_sum_formula, deriv_const_mul_field', ← translation_symmetric_perturbation τ hΔ] at h1
    rw [deriv_line_equals_fderiv (differentiable_at_zero_composition M hτ (prod_pow_units i))] at h1
    have h2 : ∀ p, theta_derivative_in_modular_direction M τ (prod_pow_units i) p * (2 * Real.pi * I) =
        fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) (prod_pow_units i)) 0 (Pi.single p 1) := by
      intro p
      rw [theta_derivative_in_modular_direction, div_mul_cancel₀ _ two_pi_I_ne_zero, ← deriv_line_equals_fderiv (differentiable_at_zero_composition M hτ (prod_pow_units i))]
      have : ∀ t : ℂ, tau_deformation_by_basis τ (t • (Pi.single p 1 : upper_triangle_indices g → ℂ)) = τ + t • symmetric_single_entry_matrix p := by
        intro t
        simp [tau_deformation_by_basis, Pi.single_apply]
      simp only [this]
    have h3 : matrix_to_symmetric_form Δ = ∑ p, matrix_to_symmetric_form Δ p • (Pi.single p 1 : upper_triangle_indices g → ℂ) := by
      ext p; simp [Pi.single_apply]
    rw [h3, map_sum] at h1
    simp only [map_smul, smul_eq_mul, ← h2] at h1
    refine mul_left_cancel₀ (frame_nonzero i) ?_
    rw [mul_add, show ∑ p, theta_derivative_in_modular_direction M τ (prod_pow_units i) p * (2 * Real.pi * I * matrix_to_symmetric_form Δ p) =
      ∑ p, matrix_to_symmetric_form Δ p * (theta_derivative_in_modular_direction M τ (prod_pow_units i) p * (2 * Real.pi * I)) from
        Finset.sum_congr rfl fun p _ => by ring, h1]
    ring
  have boolean_component_weight := Matrix.eq_zero_of_mulVec_eq_zero hf
    (v := fun o : Option (upper_triangle_indices g) => o.elim (-s) fun p => 2 * Real.pi * I * matrix_to_symmetric_form Δ p)
    (funext fun r => by
      rw [mulVec, dotProduct, Fintype.sum_option]
      exact key (f r))
  have h0 : matrix_to_symmetric_form Δ = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun boolean_component_weight (some p))).resolve_left two_pi_I_ne_zero
  rw [← symmetric_form_involutive hΔ, h0]
  simp [matrix_from_symmetric_function]

omit [NeZero M] in
theorem equivariance_under_group_action_theta_modular_forms_and_root_of_unity {γ : multiplicative_submultiplicative g} (h : γ ∈ lift_matrix_invariance g M) : ∀ τ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M (multiplicative_action_instance γ.1 τ)) := by
  have hS := spinning_well_defined_on_symplectic_instance g
  have hM := main_result_instance_gaussian_theta_transformations_3 g
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by
      rw [show multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ from identity_fixes_period_matrix_proof g τ, one_smul]⟩
  | mul γ δ _ _ h1 h2 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h2 τ hτ
    obtain ⟨r, hr, e'⟩ := h1 (multiplicative_action_instance δ.1 τ) (hS _ _ δ.2 hτ).2
    exact ⟨r * s, mul_ne_zero hr hs, by
      rw [show multiplicative_action_instance (γ * δ).1 τ = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 τ) from (hM _ _ _ γ.2 δ.2 hτ).1, e', e, smul_smul]⟩
  | inv γ _ h1 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h1 (multiplicative_action_instance γ⁻¹.1 τ) (hS _ _ γ⁻¹.2 hτ).2
    rw [← show multiplicative_action_instance (γ * γ⁻¹).1 τ = multiplicative_action_instance γ.1 (multiplicative_action_instance γ⁻¹.1 τ) from (hM _ _ _ γ.2 γ⁻¹.2 hτ).1, mul_inv_cancel,
      show multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ from identity_fixes_period_matrix_proof g τ] at e
    exact ⟨s⁻¹, inv_ne_zero hs, by rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

end Level

theorem base_existence_conjecture_holds : base_existence_conjecture_with_valid_partitions := by
  intro g c hc
  obtain ⟨M₁, h₁⟩ := main_result_30 g c hc
  obtain ⟨M₂, p₂, h₂⟩ := zero_locus_covering_property_holds g
  obtain ⟨M₃, p₃, h₃⟩ := eventual_symplectic_relation_holds g
  obtain ⟨M₄, p₄, h₄⟩ := theta_transformation_property_placeholder g 2 le_rfl
  obtain ⟨M₅, p₅, h₅⟩ := frame_nonvanishing_property_holds g
  refine ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄ * M₅, by positivity, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have D4_vec_mul_injective : 4 ∣ M := dvd_trans ⟨(M₁ + 1) * M₂ * M₃ * M₄ * M₅, by ring⟩ hd
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ D4_vec_mul_injective
  replace h₁ := h₁ M (Nat.le_of_succ_le (Nat.le_of_dvd hM
    (dvd_trans (⟨4 * M₂ * M₃ * M₄ * M₅, by ring⟩ : M₁ + 1 ∣ _) hd)))
  replace h₂ := h₂ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₃ * M₄ * M₅, by ring⟩ hd)
  replace h₃ := h₃ M hM (dvd_trans ⟨2 * (M₁ + 1) * M₂ * M₄ * M₅, by ring⟩ hd)
  replace h₄ := h₄ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₅, by ring⟩ hd) d2
  replace h₅ := h₅ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄, by ring⟩ hd)
  refine ⟨D4_vec_mul_injective, matrix_entry_differentiable_on_domain, fun T hT => finset_card_four_pow_g (membership_iff_valid_partition.1 hT), exists_permutation_root_of_unity d2, exists_nonvanishing_product_subset D4_vec_mul_injective, ?_, ?_, ?_, ?_,
    symmetric_delta_vanishing h₅⟩
  · obtain ⟨C, δ, hδ, h⟩ := h₁
    refine ⟨C, δ, hδ, fun τ ⟨hτ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ => ?_⟩
    obtain ⟨⟨c', matrix_right_inverse⟩, matrix_left_inverse, unit_shift_lemma⟩ := h τ hτ
      ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩
    refine ⟨⟨prod_pow_units.symm c', ?_⟩, fun i => ?_, fun T hT => ?_⟩
    · rwa [coefficient_sum_formula, norm_mul, root_of_unity_unit_norm_theta_modular_forms_and_root_of_unity, one_mul, Equiv.apply_symm_apply]
    · rw [coefficient_sum_formula, norm_mul, root_of_unity_unit_norm_theta_modular_forms_and_root_of_unity, one_mul]; exact matrix_left_inverse _
    · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => root_of_unity_unit_norm_theta_modular_forms_and_root_of_unity i, one_mul, dft_of_gauss_sum]
      exact unit_shift_lemma _ ((finset_property_equiv_transfer T).1 (membership_iff_valid_partition.1 hT))
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (tomatrix_inverse_data x) (fun P p_eq_maximal_ideal => by
        show eval (tomatrix_inverse_data x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, modular_e4⟩ := smooth_theta_and_homogeneous_polynomials.is_homogeneous_poly_func_comp_linear (homogeneousComponent_isHomogeneous k P) (tomatrix_inverse_data (g := g) (M := M))
        refine (modular_e4 x).trans (hP k Q hQ fun τ hτ => (modular_e4 _).symm.trans ?_)
        show eval (tomatrix_inverse_data (rational_theta_series M τ)) _ = 0
        rw [dft_of_gauss_sum]
        exact homogeneous_component_vanishes_on_scaled_eval_theta_modular_forms_and_root_of_unity P _ (fun s => p_eq_maximal_ideal _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (finset_property_equiv_transfer T).1 (membership_iff_valid_partition.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • rational_theta_series M τ := tow_map_injective (by rw [map_smul, dft_of_gauss_sum]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [finset_card_four_pow_g (membership_iff_valid_partition.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, matrix_property_3⟩ := (iff_decomposition τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, matrix_property_3⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (iff_decomposition _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', k_nonneg, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (k_nonneg 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := main_theorem_four_consequence theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities g M τ c hM d2 hτ
    have matrix_right_inverse := e1 0 c'
    have matrix_left_inverse := e2 0 c
    rw [mulVec_zero] at matrix_right_inverse matrix_left_inverse
    have unit_shift_lemma : κ * theta_series_zero_linear_term M τ c' = h 0 * ε c' * theta_series_zero_linear_term M τ c' := by
      rw [← e] at matrix_right_inverse
      exact (congrFun matrix_property_3 c').symm.trans matrix_right_inverse
    have pair_four_eq_neg_2 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn unit_shift_lemma, mul_div_cancel_left₀ _ (h0 0)]
    rw [pair_four_eq_neg_2] at matrix_left_inverse
    exact matrix_left_inverse
  · intro γ hγ
    obtain ⟨τ, hτ, h_generic⟩ := symplectic_action_faithful_holds g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (multiplicative_action_instance γ.1 τ) hτ (spinning_well_defined_on_symplectic_instance g _ _ γ.2 hτ).2
      ((iff_decomposition _ _).1 (equivariance_under_group_action_theta_modular_forms_and_root_of_unity hγ τ hτ))
    let d : multiplicative_submultiplicative g := ⟨δ, hδ⟩
    have hM' := main_result_instance_gaussian_theta_transformations_3 g
    have hfix : numerator_block (d⁻¹ * γ).1 τ = τ := by
      rw [show numerator_block (d⁻¹ * γ).1 τ = numerator_block d⁻¹.1 (multiplicative_action_instance γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show numerator_block (d⁻¹ * d).1 τ = numerator_block d⁻¹.1 (numerator_block δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact identity_fixes_period_matrix_proof g τ
    have h_gamma_remainder : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases h_generic _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [h_gamma_remainder, h1, mul_one]; exact hcg
    · right; rw [h_gamma_remainder, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem base_exists_for_all_c_holds : divisibility_base_property := base_conjecture_implies_main_result base_existence_conjecture_holds

theorem index_type_main_implies_uniform_property (hA : tree_edge) : uniform_partition_existence_conjecture := base_and_hypotheses_implies_uniform base_existence_conjecture_holds valuation_basis_expansion_main hA

end matrix_quadratic_form_bounds.extended_scheme_height_properties

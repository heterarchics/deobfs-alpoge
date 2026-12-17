module
public import Proofs.weierstrass_p_derivative_2
public import Proofs.lattice_sigma_decomposition
public import Proofs.sigma_four_decomposition
public import Proofs.lattice_coset_decomposition
public import Proofs.quadratic_form_period_bounds
public import Proofs.gauss_sum_invariance
public import Proofs.periodic_lattice_sum
public import Proofs.stabilizer_sum_invariance
public import Proofs.multivar_poly_height_bound
public import Proofs.height_nonnegativity_sigma
public import Proofs.scaling_support_canonical_height
public import Proofs.no_solution_contradiction

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open diophantine_approximation_height_bounds Real Module Matrix Complex sigma_four_decomposition sigma_four_decomposition.sigma_four_converges_to_p_sq
  sigma_four_decomposition.lattice_coset_fundamental sigma_four_decomposition.linear_form_norm_bound sigma_four_decomposition.gauss_sum_invariance
  sigma_four_decomposition.zmod_lattice_expansion sigma_four_decomposition.algebraic_gamma_existence
  sigma_four_decomposition.multivariable_polynomial_over_zmod sigma_four_decomposition.scaling_support_bound

private theorem matrix_set_size_bound_from_14_hypotheses (h_g_intro : sigma_four_converges_to_p_sq) (h_intro_var_2 : sigma_four_lattice_decomposition)
    (h_intro_40 : sigma_four_decomposition_chain) (h_phi_3 : lattice_coset_fundamental) (bounding_constant_existence_2 : linear_form_norm_bound)
    (h_denom_clearing : gauss_sum_invariance) (h_zmod_lattice : zmod_lattice_expansion) (hAlg : algebraic_gamma_existence)
    (h_intro_var_21 : multivariable_polynomial_over_zmod) (component_weight_3 : height_nonnegativity_sigma_four_decomposition) (h_intro_vars : scaling_support_bound)
    (h_root_intro : no_solution_contradiction) (h_intro_var_8 : weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2) (h_intro_param_4 : period_lower_bound_and_baker_type) :
    matrix_set_size_bound := by
  intro p _ L _ j Λ ν h_main_bound hν h_extra_58 hp
  by_contra hM
  push Not at hM
  have hpp : p.Prime := Fact.out
  set l := loc_scale (finrank ℚ L) (ht j) p with hl
  have hh := component_weight_3 L j
  obtain ⟨hp3, linear_le_tower⟩ := h_intro_vars p (finrank ℚ L) (ht j) hpp hh hp
  obtain ⟨w_measure, ν₁, α, β, det_bound_divisibility, hmax, kernel_nonzero, h_kernel_nonzero_3⟩ := h_denom_clearing p ν hν
  rw [← h_kernel_nonzero_3] at h_extra_58
  obtain ⟨Λ', h1, h2, hmem, hdist, hIm⟩ := h_phi_3 Λ p w_measure ν₁ α β hpp det_bound_divisibility
  obtain ⟨hτ, hω, -⟩ := h_intro_param_4 p L j Λ _ l hp3 h_main_bound h_extra_58 rfl
  have or_nu1_ne_zero : w_measure ≠ 0 ∨ ν₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at det_bound_divisibility
    simp at det_bound_divisibility
  obtain ⟨hN1, hN2⟩ := bounding_constant_existence_2 Λ l (max w_measure.natAbs ν₁.natAbs) w_measure ν₁ h_main_bound linear_le_tower hτ (le_max_left _ _)
    (le_max_right _ _) or_nu1_ne_zero
  have hnot : Λ'.ω₂ / 2 ∉ Λ'.lattice := Λ'.ω₂_div_two_notMem_lattice
  have hcos := h_intro_40 h_g_intro h_intro_var_2 Λ Λ' p Λ'.ω₁ (Λ'.ω₂ / 2) hmem hdist hnot
  have hper : ∀ z, ∀ ω ∈ Λ.lattice, (6 * Λ.weierstrassP (z + ω) ^ 2 - Λ.g₂ / 2) =
      6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    intro z ω hω
    rw [Λ.weierstrassP_add_coe z ⟨ω, hω⟩]
  have hasFDeriv_re_of_hasDerivAt := h_zmod_lattice Λ p w_measure ν₁ α β (fun z => 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) hper
  obtain ⟨γ, hγ⟩ := hAlg p L j Λ ![(w_measure : ZMod p), ν₁] ![(α : ZMod 2), β] kernel_nonzero h_extra_58
  have hsum : 6 * Λ'.weierstrassP (Λ'.ω₂ / 2) ^ 2 - Λ'.g₂ / 2 = ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) := by
    rw [hcos, hγ, ← hasFDeriv_re_of_hasDerivAt, h1, h2]
  obtain ⟨h_measure_bound, h_j_bound_5⟩ := h_intro_var_8 Λ'
  have h_diag_bound : γ ≠ 0 := by
    rintro rfl
    apply h_measure_bound
    rw [hsum]
    simp
  have ideal_restriction_norm_bound := h_intro_var_21 h_intro_param_4 p L j Λ _ _ γ hp3 h_main_bound h_extra_58 hγ h_diag_bound
  have h_orthogonal_nilpotent : Λ.ω₁ ≠ 0 := by
    intro h0
    have := Λ.indep.ne_zero 0
    simp [h0] at this
  have hMp : max w_measure.natAbs ν₁.natAbs ^ 4 ≤ p :=
    le_trans (Nat.pow_le_pow_left hmax 4) hM
  refine h_root_intro p (finrank ℚ L) (max w_measure.natAbs ν₁.natAbs) (ht j) ‖((γ : hypothesis_bundle_discriminant_height_main) : ℂ)‖ ‖Λ.ω₁‖
    ‖Λ'.ω₁‖ |(Λ.ω₂ / Λ.ω₁).im| (‖(w_measure : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2) |(Λ'.ω₂ / Λ'.ω₁).im| hh hp hMp
    ?_ (norm_pos_iff.mpr h_orthogonal_nilpotent) (abs_nonneg _) ?_ hIm hN2 (by simpa using ideal_restriction_norm_bound) hω ?_ ?_
  · rw [norm_pos_iff]
    intro h0
    apply h_diag_bound
    exact_mod_cast h0
  · nlinarith
  · have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [h1, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hpos.ne']
    have : (w_measure : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = Λ.ω₁ * ((w_measure : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)) := by
      field_simp
    rw [this, norm_mul]
    nlinarith [norm_nonneg Λ.ω₁]
  · intro hY
    rw [← hsum]
    exact h_j_bound_5 hY

theorem main_hypothesis_chain_c_holds : matrix_set_size_bound_chain := fun h_intro_var_8 h_intro_param_4 =>
  matrix_set_size_bound_from_14_hypotheses sigma_four_converges_to_p_sq_instance sigma_four_lattice_decomposition_main sigma_four_decomposition_chain_result
    prime_lattice_extension_exists_sigma_four_decomposition_2 period_ratio_bound_instance_quadratic_form_period_bounds mod_p_vector_unimodular_reduction_exists periodic_function_sum_identity_sigma_four_decomposition_3 sum_invariance_under_nonzero_scalar_named
    main_height_bound_chain_result height_nonnegativity_holds_sigma_four_decomposition main_theorem_6 no_solution_contradiction_proof h_intro_var_8 h_intro_param_4

end valuation_height_bounds_4.main_result_and_hypothesis_chain

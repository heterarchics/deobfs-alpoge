import Proofs.siegel_theta_symplectic
import Proofs.mod_decomposition_galois
import Proofs.gaussian_sum_bounds_2
import Proofs.gaussian_theta_summability_7
import Proofs.gaussian_theta_zero_locus
import Proofs.symmetric_matrix_convergence
import Proofs.theta_transform_conjecture
import Proofs.gaussian_theta_bounds_5
import Proofs.symplectic_matrix_id
import Proofs.gaussian_theta_summability
import Proofs.theta_transformation

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.N
open matrix_quadratic_form_bounds.extended_scheme_height_properties bounded_height_framework.gaussian_theta_transformations Matrix Complex MvPolynomial

theorem opaque_property_of_doubled_function : height_discriminant_degree_bounds.divisibility_frame_property fun g => 2 * auxiliary_bound_gn g (truncated_composition_in_kernel g) := by
  have h := alias_divisibility_from_frame_bound _
    (fun g c => max (height_discriminant_degree_bounds.frame_bound_formula g c) (auxiliary_bound_gn g (truncated_composition_in_kernel g))) symplectic_action_well_definedness_instance positive_sequence_with_symplectic_property_siegel_theta_bound
    (fun g c hc M hM => frame_nonvanishing_with_explicit_bound g c hc M ((le_max_left _ _).trans hM))
    (main_symplectic_invariance_theorem symplectic_action_well_definedness_instance theta_transform_conjecture_holds
      main_theta_local_analyticity)
  convert h using 3 with g
  rw [max_eq_right (show _ ≤ auxiliary_bound_gn g (truncated_composition_in_kernel g) from gaussian_sum_bounds.frame_bound_at_reciprocal_le_alternative_gaussian_coefficient g (positivity_siegel_theta_bound_2 g)), max_eq_left (Nat.succ_pos _)]

theorem opaque_relation_holds : height_discriminant_degree_bounds.zero_locus_membership_via_finite_set composite_bound_g_siegel_theta_bound := by
  have h := main_theorem_instance_gaussian_theta_transformations_3 _ (fun g c => max (height_discriminant_degree_bounds.theta_bound_formula g c) (auxiliary_bound_n g (truncated_composition_in_kernel g)))
    symplectic_action_well_definedness_instance positive_sequence_with_symplectic_property_siegel_theta_bound theta_transform_conjecture_holds main_theta_local_analyticity
    fun g c hc M hM => main_result_spectral_decay_concrete g c hc M ((le_max_left _ _).trans hM)
  have h' : height_discriminant_degree_bounds.closure_membership_property fun g => 2 * auxiliary_bound_n g (truncated_composition_in_kernel g) := by
    convert h using 3 with g
    rw [max_eq_right (show _ ≤ auxiliary_bound_n g (truncated_composition_in_kernel g) from gaussian_sum_bounds.theta_bound_at_reciprocal_le_gaussian_coefficient g (positivity_siegel_theta_bound_2 g)), max_eq_left (Nat.succ_pos _)]
  exact product_degree_bound_main_result _ _ (primality_from_hypothesis main_theta_local_analyticity)
    (nonzero_polynomial_in_ideal_from_symplectic_conditions symplectic_action_well_definedness_instance trivial_prop_two_holds) opaque_property_of_doubled_function main_theta_local_analyticity h'
    main_theorem_gaussian_theta_transformations_13 zero_locus_density_property_instance
    (combined_geometry_main_result nonvanishing_locus_connected_gaussian_theta_transformations_3 bounded_holomorphic_extension_main)
    local_parametrization_property_result

theorem bounded_implies_opaque (g M n : ℕ) (hn : 0 < n) (hM : auxiliary_bound_n g n ≤ M) : bounded_product_condition g M n := by
  haveI : NeZero M := ⟨by unfold auxiliary_bound_n at hM; omega⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := one_le_pow₀ (by nlinarith)
  rintro τ ⟨hτ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩
  obtain ⟨⟨c', matrix_right_inverse⟩, matrix_left_inverse, unit_shift_lemma⟩ := theta_series_norm_bounds_2 g (1 / n) (by positivity) M ((gaussian_sum_bounds.theta_bound_at_reciprocal_le_gaussian_coefficient g hn).trans hM) _ reduction_coordinate_height_dichotomy
    (fun c => tsum_le_of_sum_le' (by positivity) (gaussian_sum_bounds.gaussian_sum_alternative_bound hn
      (by have : 0 ≤ Real.pi * (1 / (n : ℝ)) ^ 2 := by positivity
          linarith)
      (fun i => by positivity) fun i => (div_le_one hM').2 (Nat.cast_le.2 (c.1 i).2.le))) τ
    ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩
  have e : (c_vertex_element g n : ℝ) = ((6 * (n : ℝ) ^ 2) ^ g) ^ 4 ^ g + 32 * n := by rw [c_vertex_element, ← pow_mul]; push_cast; rfl
  have h7 := le_self_pow₀ reduction_coordinate_height_dichotomy (by positivity : 4 ^ g ≠ 0)
  have hδ : 1 / (c_vertex_element g n : ℝ) ≤ min (1 / 2) (Real.pi * (1 / n) / 32) := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * n) (by linarith)).trans
      (le_min (one_div_le_one_div_of_le two_pos (by linarith)) ?_)
    rw [show Real.pi * (1 / (n : ℝ)) / 32 = Real.pi / (32 * n) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  refine ⟨⟨prod_pow_units.symm c', hδ.trans ?_⟩, fun i => ?_, fun T hT => ?_⟩
  · rwa [coefficient_sum_formula, norm_mul, root_of_unity_unit_norm_theta_modular_forms_and_root_of_unity, one_mul, Equiv.apply_symm_apply]
  · rw [coefficient_sum_formula, norm_mul, root_of_unity_unit_norm_theta_modular_forms_and_root_of_unity, one_mul]; linarith [matrix_left_inverse (prod_pow_units i)]
  · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => root_of_unity_unit_norm_theta_modular_forms_and_root_of_unity i, one_mul, dft_of_gauss_sum]
    refine (unit_shift_lemma _ ((finset_property_equiv_transfer T).1 (membership_iff_valid_partition.1 hT))).trans ?_
    rw [Finset.card_map, finset_card_four_pow_g (membership_iff_valid_partition.1 hT)]
    have pred_trace : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => le_trans (by positivity) (r1 i)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ pred_trace)))
      (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem opaque_main_result_siegel_theta_bound : divisibility_and_base_condition := by
  intro g n M hn hM hd
  haveI : NeZero M := ⟨hM.ne'⟩
  have derivation_i : composite_bound_g_siegel_theta_bound g ∣ M := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have D4_vec_mul_injective : 4 ∣ M := dvd_trans ⟨auxiliary_bound_gn g (truncated_composition_in_kernel g) * auxiliary_bound_n g (truncated_composition_in_kernel g), by rw [composite_bound_g_siegel_theta_bound]; ring⟩ derivation_i
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ D4_vec_mul_injective
  have h₁ := bounded_implies_opaque g M n hn (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd))
  have h₂ := (opaque_relation_holds g).2 M hM derivation_i
  have h₃ := symplectic_equivalence_of_matrices g M hM (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd)
  have h₄ := (doubling_map_symplectic_property g 2 le_rfl).2 M hM D4_vec_mul_injective d2
  have h₅ := (opaque_property_of_doubled_function g).2 M hM ((dvd_mul_right _ _).trans derivation_i)
  refine ⟨D4_vec_mul_injective, ⟨matrix_entry_differentiable_on_domain, fun T hT => finset_card_four_pow_g (membership_iff_valid_partition.1 hT), exists_permutation_root_of_unity d2, exists_nonvanishing_product_subset D4_vec_mul_injective,
    ⟨_, _, one_div_pos.2 (Nat.cast_pos.2 (by unfold c_vertex_element; positivity)), h₁⟩, ?_, ?_, ?_, symmetric_delta_vanishing h₅⟩, h₁⟩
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

theorem opaque_theorem_15 : ring_iso_image_condition := by
  intro g L hL hd σ k hk τ hτ
  have D4_vec_mul_injective : 4 ∣ L := dvd_trans ⟨auxiliary_bound_gn g (truncated_composition_in_kernel g) * auxiliary_bound_n g (truncated_composition_in_kernel g), by rw [composite_bound_g_siegel_theta_bound]; ring⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, eval_poly_mv_at⟩ := int_mod_decomposition (L := 2 * L ^ 2) (by positivity) k
  have h_k_eq : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast eval_poly_mv_at
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, exp_mul_int, map_zpow₀, hk, ← exp_mul_int, mul_div_assoc]
  have h_pos_zero_two : σ (root_of_unity_gaussian_theta_transformations L 1) = root_of_unity_gaussian_theta_transformations L k' := by
    have e1 : root_of_unity_gaussian_theta_transformations L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [root_of_unity_gaussian_theta_transformations, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, root_of_unity_gaussian_theta_transformations, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [h_k_eq]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (root_of_unity_gaussian_theta_transformations L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [root_of_unity_gaussian_theta_transformations] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : root_of_unity_gaussian_theta_transformations L k' = root_of_unity_gaussian_theta_transformations L 1 ^ k' := by
      rw [root_of_unity_gaussian_theta_transformations, root_of_unity_gaussian_theta_transformations, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [h_pos_zero_two, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := equivariant_permutation_exists_gaussian_theta_transformations_3 g L hL k' hcop
  have hε : ∀ c : shift_pair g L, twisting_factor L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := nonvanishing_on_divisible_level_holds g L hL D4_vec_mul_injective τ hτ
  have hχ' : ∀ c ∈ T, theta_series_zero_linear_term L τ c ≠ 0 := by
    rw [product_of_variables_gaussian_theta_transformations, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [eval_tau_at_c] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := (opaque_relation_holds g).2 L hL hd
    (fun c => σ (theta_series_zero_linear_term L τ (w.symm c)) / twisting_factor L k' (w.symm c))
    (fun P hP => by
      have := mod_rep_exists g L hL σ k' hcop h_pos_zero_two w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, finset_preservation_under_sigma_permutation g L hL k' D4_vec_mul_injective hcop w hw T hT, by
      rw [product_of_variables_gaussian_theta_transformations, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (theta_series_zero_linear_term L τ c) = twisting_factor L k' c * (s * theta_series_zero_linear_term L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, eval_tau_at_c] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => int_mod_decomposition hL (-y (.inr j))
    choose b q hq using fun j => int_mod_decomposition hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have h_block_mul_vec : ∀ j, ((fromBlocks (k • 1) 0 0 1 : matrix_over g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : matrix_over g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [eval_monomial_eq_theta τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      eval_monomial_eq_theta τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, h_block_mul_vec]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * h_k_eq),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [twisting_factor, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [h_block_mul_vec, yr, hw, cone_element_scalar_mult]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end matrix_quadratic_form_bounds.N

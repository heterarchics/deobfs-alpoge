import Proofs.diophantine_approximation_bounds_4
import Proofs.rational_denominator_bounds
import Proofs.symplectic_structure_decomposition
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem automorphic_triple_product_bound_implication : Ext → symmetric_matrix_trace_ideal_bound → submodule_diophantine_approximation_bound → lie_algebra_submodule_approximation_bound → conjugation_matrix_compatibility → automorphic_triple_product_bound := by
  intro E hO hR hS hK g r R₀ h_block_diag_support hg hr
  obtain ⟨c_in_o, unit_submodule_one, hO⟩ := hO r R₀ h_block_diag_support hr
  obtain ⟨nat_matrix_to_real, conditional_selector, hR⟩ := hR g r R₀ h_block_diag_support hg hr
  obtain ⟨cS, weight_function_for_triple, hS⟩ := hS g r R₀ h_block_diag_support hg hr
  have bound_iterated := poly_bound.identity_is_polynomial_growth.pow nat_matrix_to_real
  have k_leq_R_bound := ((poly_bound.const 2).mul (poly_bound.identity_is_polynomial_growth.pow c_in_o)).mul (bound_iterated.mul bound_iterated)
  obtain ⟨c, quarter_min, hc⟩ := (((((poly_bound.const 2).mul k_leq_R_bound).mul k_leq_R_bound).add ((bound_iterated.add (poly_bound.const 2)).pow cS)).add poly_bound.identity_is_polynomial_growth).bound_witness (approximation_growth_bounds.approximate_function (k := 11) h_block_diag_support (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  clear bound_iterated k_leq_R_bound
  refine ⟨c, quarter_min, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, transfer_integral_closure, galois_analytic_div, stabilizer_axioms⟩ := E.weight_div_mul_left
  obtain ⟨D₀, χ, h_chi_prop_3, h_disc_bound, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, analytic_box_measure_dynamics, pj, hB⟩ := hR (delta_i T) mm.src.2 B Y t.2.2.1 fun w h => linear_map_preserves_extension (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (map_to_real_x w)) _ (fun a x => by
      have := map_mem_extension (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [height_bounds_and_theta_series_approximation.G.matrix_cast_mul] at this) _ (((stabilizer_axioms g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, h_finite_sub, B', mem_A_j_div_mem_A_j, st, s1, s2, hB'⟩ := hS (delta_i T') mm.tgt.2 D P' pj'
  obtain ⟨integer_matrix_one, k⟩ := main_approximation_theorem_structure_compatibility_and_submodule_decomposition E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_chi_prop_3.ne'
  have hq : ∀ X : neighborhood_structure r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => mem_extension_implies_mem (K := ℚ) (ho ℚ X x)
  have closure_under_ops_3 : ∀ X : neighborhood_structure r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have witt_trunc_lift : ∀ a b : theta_series_lie_algebra.is_product_function g r ℚ, (bilinear_form_from_column ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, symplectic_structure D P' a → symplectic_structure D P' b → bilinear_form_from_column ℚ a b ∈ L := fun a b x y =>
    closure_under_ops_3 _ (witt_trunc_lift a b) fun i j => integer_matrix_one _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ : ∃ pr : theta_series_lie_algebra.is_product_function g r ℚ →ₗ[ℚ] theta_series_lie_algebra.is_product_function g r ℚ, (∀ w, symplectic_structure D P' (pr w)) ∧
      (∀ w, cauchy_approximation (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, is_clearable_by_scaling 1 w → is_clearable_by_scaling D (pr w) :=
    ⟨(D : ℚ)⁻¹ • cauchy_approximation (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact idempotent_matrix_eigenvalue pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, cauchy_approximation P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact vec_mat_map_ring_hom (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (stabilizer_axioms g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, decomposition_with_commuting_factors⟩ := spiece_action_decomposition E (one_mem _) p hs mm.tgt
  have matrix_conjugate := (galois_analytic_div g r _ (block_matrix_property E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : matrix_over g ℚ) = 1 from height_bounds_and_theta_series_approximation.G.map_one_matrix_lie_subalgebra_constructions_and_rational_maps, Matrix.one_mul] at v1 decomposition_with_commuting_factors
  generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 p s) T' = T₁ at hw n₁ v1 decomposition_with_commuting_factors matrix_conjugate
  have a₁ := ((transfer_integral_closure g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (stabilizer_axioms g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, boolean_component_weight, hss⟩ := ((stabilizer_axioms g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, submodule_of_sub (c : ℚ) 0 (v + (c : ℚ) • p) (X + bilinear_form_from_column ℚ p v + (2 * c : ℚ) • s) ∈ theta_series_lie_algebra.minimal_sub_object T₁ →
      submodule_of_sub (c : ℚ) 0 v X ∈ combined_lie_algebra ⊥ T' := fun c v X h => (matrix_conjugate _).2 (by
    rw [conjugation_transform_law E (one_mem _) p hs c height_bounds_and_theta_series_approximation.G.zero_is_central]
    simpa [bilinear_map_equality, combined_lie_algebra] using le_sup_left (b := pair_well_formed g ⊥) h)
  have h_prob_indep_16 : poly_q_is (theta_series_lie_algebra.minimal_sub_object T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (omega_is_good γ.1)) := fun v h => (hB' v).2 (eigenvalue_condition_iff.2
    (sub_eq_zero.1 (Matrix.ext fun i j => rational_divisible_by_all_naturals_is_zero fun N triangular_action_conditions => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-bilinear_form_from_column ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((mk_false_characterization E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N triangular_action_conditions
      obtain ⟨x, hx⟩ := (membership_char_q_scaled.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : p_ne_two_jet_integral_uniqueness (theta_series_lie_algebra.minimal_sub_object T₁) ≤ L := fun S h => closure_under_ops_3 S (t₁.2.1 S h) fun i j => rational_divisible_by_all_naturals_is_zero fun N triangular_action_conditions => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((mk_false_characterization E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N triangular_action_conditions
    simpa using e _ (hχ i j).2.2.2
  have g_at_base := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [bracket_self_zero_bounded_integer_lifts_and_rational_submodules, central_element] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at g_at_base
  obtain ⟨w, embed_torsion⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have bound_n_H : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← embed_torsion, map_sub]; abel
  have downward_map : is_clearable_by_scaling D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := g_at_base 1 one_pos
    have := ((hb.divisibility_lift_from_elements pj.1 (one_dvd _)).sub_2 (minimum_exponential_sum_implies_zero_derivative b hb)).add ((hz.bounded_div_instance pj.1).divisibility_lift_from_elements pj.1 (by simp))
    nth_rewrite 1 [bound_n_H b z 1 e] at this
    simpa using this
  have avg_det := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, teichmuller_lift_zero_teichmuller_lift_aggregation⟩ : ∃ X, -((2 : ℚ) • s) + bilinear_form_from_column ℚ (-p) w = X := ⟨_, rfl⟩
  have approximation_step_ten : X.IsSymm := teichmuller_lift_zero_teichmuller_lift_aggregation ▸ (hs.smul _).neg.add (witt_trunc_lift _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have h_clearable_scaling : is_clearable_by_scaling (D * D) Ω := eΩ ▸ membership_char_q_scaled.2 ⟨avg_det, fun i j => by
    obtain ⟨q, q0, V, eval_at_point_derivation_wronskian_galois_invariance⟩ := exists_denominator_bound_for_rational_matrix (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := g_at_base q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.divisibility_lift_from_elements avg_det (one_dvd _)).add ((((is_clearable_by_scaling.int V).make_tuple hz).bounded_div_instance pj.1).divisibility_lift_from_elements avg_det (by simp))).sub_2
      (downward_map.make_tuple (minimum_exponential_sum_implies_zero_derivative b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + bilinear_form_from_column ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • bilinear_form_from_column ℚ (V.map Int.cast) z - bilinear_form_from_column ℚ w (pr b)) -
        bilinear_form_from_column ℚ (pr (-p)) (pr b) := by
      rw [← teichmuller_lift_zero_teichmuller_lift_aggregation, eval_at_point_derivation_wronskian_galois_invariance]
      exact tensor_product_algebraic_identity (bound_n_H b z q e) embed_torsion _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, integer_matrix_one _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, col_dot_symm, e_map_i_idempotent⟩ : ∃ c₀ : neighborhood_structure r ℚ, c₀.IsSymm ∧ is_clearable_by_scaling (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      h_clearable_scaling.bounded_div_instance (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X approximation_step_ten)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have h_gamma_bound_2 := ((E.fr.hL2 g).2.1 γ).1
  have h_symplectic_mem := SymplecticGroup.mem_iff'.1 h_gamma_bound_2
  have three_way_shifted_sum : principal_element_conditions h_finite_sub B' L := ⟨mem_A_j_div_mem_A_j.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det h_gamma_bound_2)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det h_gamma_bound_2)] at y ⊢
    change symplectic_form_pair _ _ ∈ L
    rw [bilinear_form_scaled_by_congruence (h_symplectic_mem.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, semisimple_ad_reach_zero⟩ := spiece_action_decomposition E h_gamma_bound_2 (omega_is_good γ.1 * -w) sc.neg mm.tgt
  have y0_in_domain_X : abs_ev T' + matrix_map_K_to_C ℝ (-w) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (B'.comap (mulLeftLinearMap _ ℚ (omega_is_good γ.1))) := by
    have := add_mem (monotone_bounded_integer_lifts_and_rational_submodules h_prob_indep_16 boolean_component_weight) (map_mem_extension (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show map_to_real_x p = matrix_map_K_to_C ℝ p from rfl, ← height_bounds_and_theta_series_approximation.G.map_add_matrix, show p + pr (-p) = -w by rw [← embed_torsion]; abel] at this
  have q_bracket_bound : map_to_real_x (omega_is_good γ.1 * -w) = toR (omega_is_good γ.1) * matrix_map_K_to_C ℝ (-w) := height_bounds_and_theta_series_approximation.G.matrix_cast_mul _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, h_finite_sub, B', block_matrix_property E h_gamma_bound_2 _ sc.neg, denominator_clearing_block_matrix ((is_clearable_by_scaling.int γ.1).divisibility_lift_from_elements col_dot_symm.1 (one_dvd _))
    (((is_clearable_by_scaling.int γ.1).mul downward_map.neg_2).divisibility_lift_from_elements col_dot_symm.1 ⟨2 * D₀ * D, by ring⟩) col_dot_symm.neg_2,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨three_way_shifted_sum, bound_matrix_monotone s1 up, bound_matrix_monotone s2 up, bound_matrix_monotone t.2.2.2 (by omega)⟩, ((stabilizer_axioms g r _ n₂).2.1 _ _ _ three_way_shifted_sum).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact mem_A_j_div_mem_A_j, ?_, ?_⟩⟩
  · rw [v2, q_bracket_bound, ← Matrix.mul_add]
    exact linear_map_preserves_extension (mulLeftLinearMap _ ℝ (toR (omega_is_good γ.1))) _ (fun a x => by
      have := map_mem_extension (K := ℝ) (U := B') (A := omega_is_good γ.1 * a) x
      rwa [height_bounds_and_theta_series_approximation.G.matrix_cast_mul] at this) _ y0_in_domain_X
  · have bound_iterated : bilinear_form_from_column ℝ (matrix_map_K_to_C ℝ (pr (-p))) (abs_ev T' + matrix_map_K_to_C ℝ (-w)) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L := linear_map_preserves_extension (bilinear_form_from_column ℝ _) _
      (fun a x => tensor_product_base_change (K := ℝ) _ a ▸ map_mem_extension (bL _ a (r1 _) ((hB' a).1 x))) _ y0_in_domain_X
    have k_leq_R_bound := add_mem (monotone_bounded_integer_lifts_and_rational_submodules lL hss) (height_bounds_and_theta_series_approximation.G.real_matrix_lifts_to_complex.2 (add_mem (map_mem_extension (K := ℝ) e_map_i_idempotent) (Submodule.smul_mem _ (2 : ℝ)⁻¹ bound_iterated)))
    have card_le_two_pow_T : make_tuple (toR (omega_is_good γ.1) * matrix_map_K_to_C ℝ (-w)) (toR (omega_is_good γ.1) * abs_ev T') = bilinear_form_from_column ℝ (matrix_map_K_to_C ℝ (-w)) (abs_ev T') :=
      (bilinear_form_scaled_by_congruence (k := 1) (by
        have := congrArg (matrix_map_K_to_C ℝ) h_symplectic_mem
        rw [height_bounds_and_theta_series_approximation.G.matrix_cast_mul, height_bounds_and_theta_series_approximation.G.matrix_cast_mul, height_bounds_and_theta_series_approximation.G.map_all_ones_matrix] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [semisimple_ad_reach_zero, q_bracket_bound, card_le_two_pow_T, quadratic_form_decomposition_identity embed_torsion teichmuller_lift_zero_teichmuller_lift_aggregation, ← add_assoc, ← decomposition_with_commuting_factors]
end theta_series_lie_algebra.derivation_eval_structure
end
section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension matrix_cast_mul map_smul_matrix map_sub_matrix_lie_subalgebra_constructions_and_rational_maps map_all_ones_matrix lie_subalgebra_of_predicate ad_real_span_closure span_of_pairwise_products bounded_rational_matrix_lie_algebra_height_and_submodule strict_inequality_condition period_domain_seminorm_axiom_bundle left_mul_end right_mul_end base_case_zero_power)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem height_decomposition_bound_implication (pair_descent : orbit_topology_axioms) (card_bound_2 : pair_product_compatibility_axioms) : Ext → symplectic_idempotent_statement → integral_power_series_subring → existence_of_generator := by
  intro E hS hD g r R₀ hR hg hr
  have F : period_domain_seminorm_axiom_bundle := ⟨E.fr.complexification_tensor_lift_2, E.fr.hL2, E.weight_div_mul_left.1, E.weight_div_mul_left.2.1, E.weight_div_mul_left.2.2.1, E.weight_div_mul_left.2.2.2.1, E.weight_div_mul_left.2.2.2.2.1, E.weight_div_mul_left.2.2.2.2.2.1, pair_descent, card_bound_2⟩
  obtain ⟨cS, weight_function_for_triple, hS⟩ := hS g R₀ hR hg
  have restrict_first_coords := (((polynomial_growth_bounds_5.const (Fintype.card (fin_g_coproduct g))).add polynomial_growth_bounds_5.iterate_R_ge_two).add (((polynomial_growth_bounds_5.identity_is_polynomial_growth.pow 2).add polynomial_growth_bounds_5.iterate_R_ge_two).pow cS)).add polynomial_growth_bounds_5.identity_is_polynomial_growth
  obtain ⟨c, quarter_min, hc⟩ := ((restrict_first_coords.pow 9).add (((polynomial_growth_bounds_5.iterate_R_ge_two.mul restrict_first_coords).mul restrict_first_coords).mul ((polynomial_growth_bounds_5.iterate_R_ge_two.mul polynomial_growth_bounds_5.identity_is_polynomial_growth).mul polynomial_growth_bounds_5.identity_is_polynomial_growth))).bound_witness (approximation_growth_bounds.approximate_function (k := 1) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨c, quarter_min, fun X T m ⟨γ, N, hγ, hN, matrix_entry_bound_conjTranspose⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, n_diagonal_twist, submatrix_2, exp_decay_factor, e0, C⟩ := existence_of_idempotent_with_structure E F (F.action_preserves_cartan_and_transforms_image m hγ).1 matrix_entry_bound_conjTranspose
  obtain ⟨k, bilinear_form_g_invariance, α, s, ⟨D, A, zero_pos_def, analytic_box_measure_dynamics, A_j_is_valid_bound, eA⟩, e⟩ := hS _ ε submatrix_2 exp_decay_factor C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le bilinear_form_g_invariance
  have dg : (diagonal fun i : fin_g_coproduct (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← up_one_add_up_one_eq_one k g₁, mul_add, scalar_mul_commutes_with_lift (vandermonde_commutes_with_diagonal _ _), scalar_mul_commutes_with_lift (vandermonde_commutes_with_diagonal _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans scale_zero_id) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (fin_g_coproduct (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, h_poly_map, B₁, eT, t, r1⟩ := decomposition_with_structured_data E F hD (P := P) C s e zero_pos_def
    (bounded_rational_matrix_lie_algebra_height_and_submodule.up (show bounded_rational_matrix_lie_algebra_height_and_submodule ((N ^ 2 + 2) ^ cS) _ from ⟨A, A_j_is_valid_bound, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := block_matrix_property E s (0 : theta_series_lie_algebra.is_product_function _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, six_zero_instance α 0 0 * β * omega_is_good γ.1,
    _, T₀, m₀, T₁, m₁, h_poly_map, B₁, _, integral_closed_mul (integral_closed_mul p pβ) (F.of_symm_c hγ),
    ((denominator_clearing_block_matrix ⟨zero_pos_def, A, eA⟩ (denominator_clearing_zero_matrix zero_pos_def) (denominator_clearing_zero_matrix zero_pos_def)).mul n_diagonal_twist).mul (is_clearable_by_scaling.int γ.1), ?_, ?_, predicate_monotone_in_Y t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : matrix_over 0 ℚ) 0, scale_zero_id, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have triangular_action_conditions := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have vanishing_propagation := triangular_action_conditions.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change mobius_transform_matrix_quadratic_form_bounds _ T = _
    rw [((F.galois_division_valuation _ r T m).2.2.2 _ (F.of_symm_c hγ)).2.2 _ (integral_closed_mul p pβ), ← F.action_via_norm,
      ((F.galois_division_valuation _ r _ (F.action_preserves_cartan_and_transforms_image m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end theta_series_lie_algebra.derivation_eval_structure
end
section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem inductive_height_descent_bound_long_chain : Ext → composition_compatibility_prop_theta_series_lie_algebra → quotient_ker_one_minus_sigma_mod_range → symplectic_equivalence_statement → automorphic_triple_product_bound → integral_power_series_subring → existence_of_generator → cohomological_dimension_growth_bound → shifted_cohomological_bound → filtration_pair_compatibility → height_bounds_and_theta_series_approximation.inductive_height_descent_bound := by
  intro E g2 h0 hQ hL hD hN hH hP hB g M lv r R₀ hR hg hr hM
  obtain ⟨-, -, -, -, graded_alg_hom_iterated, gc⟩ := E.b
  have M0 : 0 < M := (lv g le_rfl).elim fun _ x => x.elim fun _ y => y.compatible_structure_canonical_family.1
  obtain ⟨cN, bN, hN⟩ := hN g r R₀ hR hg hr
  obtain ⟨cH, normalized_j_derivative_factor, hH⟩ := hH g M (lv g le_rfl) r R₀ hR hg hr hM
  choose! countable_polynomial conditional_selector hP using fun a (ha : a ≤ g) => hP a M (lv a ha) (g - a) r R₀ hR ((Nat.sub_le g a).trans hg) (ha.trans hg) hr hM
  choose! supported_by_K_only bL hL using fun a (ha : a ≤ g) => hL a r R₀ hR (ha.trans hg) hr
  choose! box_theta_transform bQ hQ using fun a (ha : a ≤ g) => hQ a r R₀ hR (ha.trans hg) hr
  obtain ⟨c1, bound_iterated, h1⟩ : ∃ c1 ≤ approximation_growth_bounds.E 13 R₀, ∀ a ≤ g, countable_polynomial a + supported_by_K_only a + box_theta_transform a + cH + Fintype.card (coefficient_sum_type a r M) ^ 2 ≤ c1 :=
    ⟨_, le_rfl, fun a ha => by
      have x1 := conditional_selector a ha
      have c0_prime_bound := bL a ha
      have n0_times_c0_cubed_bound := bQ a ha
      have delta_le_v0_times_two_pow_T := ha.trans hg
      exact (approximation_growth_bounds.approximate_function (k := 12) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))⟩
  have indexed_family_pullback_along_sigma := (polynomial_growth_bounds_5.identity_is_polynomial_growth.add polynomial_growth_bounds_5.iterate_R_ge_two).pow cN
  have complex_coeq_id := (indexed_family_pullback_along_sigma.add polynomial_growth_bounds_5.iterate_R_ge_two).pow c1
  obtain ⟨c, quarter_min, hc⟩ := ((((polynomial_growth_bounds_5.const c1).mul (complex_coeq_id.mul (complex_coeq_id.add polynomial_growth_bounds_5.one_2))).add (complex_coeq_id.mul complex_coeq_id)).add
    ((((indexed_family_pullback_along_sigma.mul complex_coeq_id).add ((complex_coeq_id.add indexed_family_pullback_along_sigma).add (((polynomial_growth_bounds_5.one_2.add polynomial_growth_bounds_5.identity_is_polynomial_growth).add polynomial_growth_bounds_5.iterate_R_ge_two).pow c1))).add polynomial_growth_bounds_5.iterate_R_ge_two).pow c1)).bound_witness (approximation_growth_bounds.approximate_function (k := 13) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  clear conditional_selector bL bQ bN normalized_j_derivative_factor bound_iterated
  refine ⟨c, quarter_min, fun X T k _ y span_of_pair hT height_data_distance => ?_⟩
  clear quarter_min hR hg hr hM
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, analytic_box_measure_dynamics, eα, t, ad, boolean_component_weight, ins⟩ := hN X T hT.1 height_data_distance
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, h_mu_property⟩ := (lv (g₀ + g₁) (by omega))
  obtain ⟨_, _, lv_g0_result⟩ := (lv g₀ (by omega))
  obtain ⟨_, _, lv_result⟩ := (lv g₁ (by omega))
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change mobius_transform_matrix_quadratic_form_bounds α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, eta_to_fourth, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad boolean_component_weight
  have := p₂.2.1
  have := product_sum_eval k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl analytic_box_measure_dynamics (by omega)
  have double_submodule_via_product := up X Y (countable_polynomial g₁) le_rfl le_rfl (by omega)
  have hX := (hc X span_of_pair).2
  beta_reduce at hX
  have kernel_vanishes_on_range_complement : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 double_submodule_via_product kernel_vanishes_on_range_complement hX1
  refine ⟨g₀, by omega, T₀ + corner_pair g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' union_finset 𝔲 Z hu z matrix_conjugate log_cubed_bound_result nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ countable_polynomial g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
    have a := ((h0.1 _ _).2.2.2 k y (complement_level_set_sup (graded_alg_hom_iterated _ r M _ _ h_mu_property) hT.1) hT.2.2).1
    have a₁ : minimal_height_height_bounds_and_theta_series_approximation (co M (combine_tori T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : minimal_height_height_bounds_and_theta_series_approximation (co M (T₀ + corner_pair g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (coefficient_sum_type g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (complement_level_set_sup (graded_alg_hom_iterated _ r M _ _ lv_g0_result) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (coefficient_sum_type g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have edge_valuation_dichotomy := relation_implies_nonneg nb
  obtain ⟨n₁, s1, s2, cancellation_mod_three, -⟩ := shift E m₁ eta_to_fourth.neg
  have eta_bound_2 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S eta_to_fourth
  have good_seq_property : theta_series_lie_algebra.good_sequence_properties (mk true 𝔨 B L) (T₁ + corner_pair g₁ (-S)) := ((E.weight_div_mul_left.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ boolean_component_weight, by rwa [cancellation_mod_three, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, param_bound⟩ := gc _ r M M0 h_mu_property.p_adic_main_theorem σ (sigma_fixes_gauss_sum M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, h_gal_condition⟩ := gc _ r M M0 lv_g0_result.p_adic_main_theorem σ (sigma_fixes_gauss_sum M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 lv_result.p_adic_main_theorem σ (sigma_fixes_gauss_sum M0 z) _ n₁
  obtain ⟨γ, h_gamma_sub_delta, d_composed, rfl⟩ := integral_scalar_relation E (graded_alg_hom_iterated _ r M _ _ h_mu_property) param_bound matrix_conjugate
  obtain ⟨γ₀, integral_scalar_relation_2, h_integral_relation, e₀⟩ := integral_scalar_relation E (graded_alg_hom_iterated _ r M _ _ lv_g0_result) log_cubed_bound_result h_gal_condition
  have h_integral_matrix_result := hQ g₀ (by omega) γ₀ 1 1 _ Z _ _ integral_scalar_relation_2 one_is_integral_in_matrix_bundle h_integral_relation (poly_q.ring_hom_one_matrix_quadratic_form_bounds_2 ▸ is_clearable_by_scaling.int 1) (property_closed_under_sup hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at h_integral_matrix_result
  obtain ⟨sum_problem_instance_parameters, mk₂, -⟩ := ((E.p_adic_main_theorem.2.1 _ _).1 σ _ _ _ (((E.p_adic_main_theorem.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (digit_weighted_with_piecewise_gamma r)
  change compatible_isomorphism_structure σ (combine_tori _ _) (combine_tori _ _) _ at mk₂
  rw [eta_bound_2, ← eα] at mk₂
  obtain ⟨β, pβ, span_of_algebra_map_image, eβ⟩ := g2 _ r σ T U _ u sum_problem_instance_parameters α pα mk mk₂
  obtain ⟨u', -, valuation_prime_not_dvd⟩ := ((E.p_adic_main_theorem.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, h_finite_sub, B', h_prime_bound_2, hl_result, h_mem_condition, t', mem_A_j_div_mem_A_j⟩ := hL g₁ (by omega) σ _ _ _ Y 𝔨 B L mk₁ t good_seq_property
  obtain ⟨β₂, h_beta_exists_3, h_beta_4, h_beta2_exists⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ h_prime_bound_2 hl_result
  have h_bound_120 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ supported_by_K_only g₁ + Y) _ 𝔨 B h_finite_sub B' L 𝔲 (predicate_monotone_in_Y t (Nat.le_add_left _ _))
    (predicate_monotone_in_Y t' (Nat.le_add_right _ _)) good_seq_property mem_A_j_div_mem_A_j hu (eta_bound_2.symm ▸ ins) h_integral_matrix_result
  rw [eta_bound_2, ← eα, ← h_beta2_exists, eβ, ← ((E.weight_div_mul_left.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ h_beta_exists_3] at h_bound_120
  have prod_measure_fact := integral_closed_mul h_beta_exists_3 pβ
  have h_val_ext := (E.weight_div_mul_left.2.2.2.2.2.1 _ r _ prod_measure_fact).1
  have h_q_bound := hQ _ le_rfl (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (integral_closed_mul h_gamma_sub_delta h_val_ext) (E.weight_div_mul_left.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using d_composed.mul ((h_beta_4.mul (dα.opaque_ext_implies_bound span_of_algebra_map_image valuation_prime_not_dvd)).action_preserves_membership prod_measure_fact.1)) ((dα.action_preserves_membership pα.1).up hl_result.1) hu h_bound_120
  rw [action_inv_right E pα hT.1, ((E.weight_div_mul_left.2.2.2.1 _ r _ ((E.weight_div_mul_left.2.2.2.1 _ r U mk.tgt).2.2.2 _ prod_measure_fact).1).2.2.2 _ h_val_ext).2.2 _ h_gamma_sub_delta,
    action_inv_right E prod_measure_fact mk.tgt] at h_q_bound
  refine count_monotonicity h_q_bound (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (supported_by_K_only g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 analytic_box_measure_dynamics).trans v2
    have bound_g_by_beta_J : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast h_mem_condition) v1
    have height_one_spectrum_at_five : (1 + Z + 2) ^ box_theta_transform g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end theta_series_lie_algebra.derivation_eval_structure
end

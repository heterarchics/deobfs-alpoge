import Proofs.degree_bound_computation
import Proofs.minkowski_rank_instance
import Proofs.root_height_bounds
import Proofs.bivariate_coeff_encoding
import Proofs.house_function_properties
import Proofs.formal_derivative_properties
import Proofs.shift_eval_degree_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem height_mul_le_add_algebraic_number_theory_minkowski_2 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := by
  unfold log_house
  have hx : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc house ((x : F) * y) ≤ house (x : F) * house (y : F) := house_mul_le _ _
    _ ≤ max 1 (house (x : F)) * max 1 (house (y : F)) :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity)

private theorem aux_bound_le_main_bound {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : helper_nat_expression a N 1 ≤ poly_bound_pow24_a a N := by
  set s := a + N + 2 with hs
  have hypotheses_implication_chain : 5 ≤ s := by omega
  have h1 : N + 1 ≤ s := by omega
  have h2 : a * N + 1 ≤ s ^ 2 := by nlinarith
  have h3 : N - 1 + 1 ≤ s := by omega
  have hR : (3 * N + 1) * (3 * a * N + 1) + dimension_bound_upper a N ≤ 14 * s ^ 3 := by
    unfold dimension_bound_upper; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hS : (2 * N + 1) * (2 * a * N + 1) + dimension_bound_lower a N ≤ 6 * s ^ 3 := by
    unfold dimension_bound_lower; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hC : house_bound_coefficient_root_height_bounds_3 a N ≤ 64 * s ^ 14 := by
    unfold house_bound_coefficient_root_height_bounds_3
    calc 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 ≤ 64 * s ^ 6 * (s ^ 2) ^ 4 := by gcongr
      _ = 64 * s ^ 14 := by ring
  have h_unit_valuation : 14 * s ^ 3 + 3 ≤ s ^ 14 := by
    have : 15 * s ^ 3 ≤ s ^ 11 * s ^ 3 := Nat.mul_le_mul_right _ (by
      calc 15 ≤ 5 ^ 11 := by norm_num
        _ ≤ s ^ 11 := Nat.pow_le_pow_left hypotheses_implication_chain 11)
    have : 3 ≤ s ^ 3 := by nlinarith [Nat.pow_le_pow_left hypotheses_implication_chain 3]
    calc 14 * s ^ 3 + 3 ≤ 15 * s ^ 3 := by omega
      _ ≤ s ^ 11 * s ^ 3 := by assumption
      _ = s ^ 14 := by ring
  have e7_weight_finset : 1300 ≤ s ^ 7 := (by norm_num : 1300 ≤ 5 ^ 7).trans (Nat.pow_le_pow_left hypotheses_implication_chain 7)
  unfold helper_nat_expression poly_bound_pow24_a
  rw [← hs]
  calc 1 * ((3 * N + 1) * (3 * a * N + 1) + dimension_bound_upper a N) *
          (house_bound_coefficient_root_height_bounds_3 a N + (3 * N + 1) * (3 * a * N + 1) + dimension_bound_upper a N + 3) +
        1 * ((2 * N + 1) * (2 * a * N + 1) + dimension_bound_lower a N) *
          (house_bound_coefficient_root_height_bounds_3 a N + (2 * N + 1) * (2 * a * N + 1) + dimension_bound_lower a N + 3)
      ≤ 1 * (14 * s ^ 3) * (64 * s ^ 14 + 14 * s ^ 3 + 3) + 1 * (6 * s ^ 3) * (64 * s ^ 14 + 6 * s ^ 3 + 3) := by
        have e1 : house_bound_coefficient_root_height_bounds_3 a N + (3 * N + 1) * (3 * a * N + 1) + dimension_bound_upper a N + 3 ≤
            64 * s ^ 14 + 14 * s ^ 3 + 3 := by omega
        have e2 : house_bound_coefficient_root_height_bounds_3 a N + (2 * N + 1) * (2 * a * N + 1) + dimension_bound_lower a N + 3 ≤
            64 * s ^ 14 + 6 * s ^ 3 + 3 := by omega
        gcongr
    _ ≤ 1 * (14 * s ^ 3) * (65 * s ^ 14) + 1 * (6 * s ^ 3) * (65 * s ^ 14) := by gcongr <;> omega
    _ = 1300 * s ^ 17 := by ring
    _ ≤ s ^ 7 * s ^ 17 := Nat.mul_le_mul_right _ e7_weight_finset
    _ = s ^ 24 := by ring

private theorem n_leq_bound_upper {a N : ℕ} (ha : 1 ≤ a) : N ≤ coarse_degree_bound a N := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold coarse_degree_bound
  nlinarith

theorem irreducible_polynomial_condition_holds : irreducible_polynomial_condition poly_bound_pow24_a := by
  have h0 := irreducible_wronskian_coprimality
  have hp := factorization_derivative_nonvanishing
  intro a N F _ _ index_type_b_index_type_construction α₁ β₁ h_aux_3 Λ hD
  have hΛ := hD.nonneg
  have h_ring := hD.form
  have h_nonvanishing := hD.data
  have power_series_homogenized_eval : ∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hD.size
  have hN1 : 1 ≤ N := by have := h_nonvanishing.N2; omega
  have hC : 1 ≤ house_bound_coefficient_root_height_bounds_3 a N := Nat.succ_le_of_lt (by unfold house_bound_coefficient_root_height_bounds_3; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (house_bound_coefficient_root_height_bounds_3 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ house_bound_coefficient_root_height_bounds_3 a N); linarith
  obtain ⟨hs_result, h_power_series_eval⟩ := height_log_bound_holds_unconditionally a N F index_type_b_index_type_construction Λ hΛ h_ring power_series_homogenized_eval
  obtain ⟨h_extend_r, h_root_height_bound_3, h_root_height_bound_2, root_height_bound⟩ := instance_algebraic_number_theory_minkowski_2 F _ _ (big_matrix_root_height_bounds_3 a N (eval_substitute index_type_b_index_type_construction)) _ hl hs_result
  obtain ⟨lie_algebra_polynomial_separation, h_separation, h_separation_3, polynomial_separation⟩ := instance_algebraic_number_theory_minkowski_2 F _ _ (small_matrix a N (eval_substitute index_type_b_index_type_construction)) _ hl h_power_series_eval
  have h_monic_hom : monic_homogeneous_degree_condition a N (lift_to_field index_type_b_index_type_construction) := h_ring.monic_preserved_under_field_map (algebraMap (𝓞 F) F)
  have h_option_equiv_eq : (eval_substitute index_type_b_index_type_construction).map (mapRingHom (algebraMap (𝓞 F) F)) = map_aeval_to_polynomial (lift_to_field index_type_b_index_type_construction) := (discriminant_commutes_with_ring_map_root_height_bounds_3 _ index_type_b_index_type_construction).symm
  obtain ⟨isderm_implies_homogeneity, log_lead_exists, hbF, -⟩ := constructed_polynomial_monic_degree_properties h_monic_hom
  have property_preserved_map := property_preserved_under_field_map (algebraMap F (AlgebraicClosure F)) h_monic_hom
  have h_irred_preserved := dehomogenization_preserves_irreducibility property_preserved_map h_nonvanishing.irreducible_of_monic_mod_maximal
  have alg_hom_linear_form_eq : map_aeval_to_polynomial ((lift_to_field index_type_b_index_type_construction).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (map_aeval_to_polynomial (lift_to_field index_type_b_index_type_construction)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := discriminant_commutes_with_ring_map_root_height_bounds_3 _ _
  rw [alg_hom_linear_form_eq] at h_irred_preserved
  obtain ⟨coefficients_result, h_homogeneity_result⟩ := h0 irreducible_separability_statement_root_height_bounds_3_3 F N (map_aeval_to_polynomial (lift_to_field index_type_b_index_type_construction)) isderm_implies_homogeneity log_lead_exists hN1 h_irred_preserved
  obtain ⟨h_obtained_3, -, h_eval_sub, -⟩ := main_rank_conjecture_holds a N (𝓞 F) (eval_substitute index_type_b_index_type_construction) F (algebraMap (𝓞 F) F) hN1 (by rw [h_option_equiv_eq]; exact hbF)
  rw [h_option_equiv_eq] at h_obtained_3 h_eval_sub
  have finrank_submodule_x := h_obtained_3 fun u w hu _ hR => coefficients_result u w hu.1 hR
  have h_lt_bound_2 := h_eval_sub fun x y _ hy hxy => h_homogeneity_result x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_extend_r * lie_algebra_polynomial_separation, mul_ne_zero h_root_height_bound_3 h_separation, ?_, ?_⟩
  · have h_block_diag_support := real_log_inequality 1 ((3 * N + 1) * (3 * a * N + 1)) (dimension_bound_upper a N) _ Λ hΛ hC
    have weight_function_for_triple := real_log_inequality 1 ((2 * N + 1) * (2 * a * N + 1)) (dimension_bound_lower a N) _ Λ hΛ hC
    rw [Nat.cast_one, one_mul] at h_block_diag_support weight_function_for_triple
    calc log_house (h_extend_r * lie_algebra_polynomial_separation) ≤ log_house h_extend_r + log_house lie_algebra_polynomial_separation := height_mul_le_add_algebraic_number_theory_minkowski_2 _ _
      _ ≤ _ := add_le_add (h_root_height_bound_2.trans h_block_diag_support) (h_separation_3.trans weight_function_for_triple)
      _ = (helper_nat_expression a N 1 : ℝ) * (1 + Λ) := by unfold helper_nat_expression; push_cast; ring
      _ ≤ (poly_bound_pow24_a a N : ℝ) * (1 + Λ) := by
        gcongr
        exact aux_bound_le_main_bound h_nonvanishing.a1 h_nonvanishing.N2
  · intro p _ σ hu hkp
    have energy_eq : ∀ E : 𝓞 F, IsUnit (σ E) → (witt_vector_constant_coeff.comp σ) E ≠ 0 := fun E hE =>
      (hE.map witt_vector_constant_coeff).ne_zero
    have rR := root_height_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_constant_coeff.comp σ) (energy_eq h_extend_r (isUnit_of_mul_isUnit_left (by rwa [← map_mul])))
    have multiply_by_function_linear_map := polynomial_separation (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_constant_coeff.comp σ) (energy_eq lie_algebra_polynomial_separation (isUnit_of_mul_isUnit_right (by rwa [← map_mul])))
    have monic_homogeneous : monic_homogeneous_degree_condition a N (reduce_mod_p_witt σ index_type_b_index_type_construction) := by rw [witt_map_commutes_with_polynomial_map]; exact h_ring.monic_preserved_under_field_map _
    have point_map_eval : (eval_substitute index_type_b_index_type_construction).map (mapRingHom (witt_vector_constant_coeff.comp σ)) = map_aeval_to_polynomial (reduce_mod_p_witt σ index_type_b_index_type_construction) := by
      rw [witt_map_commutes_with_polynomial_map]; exact (discriminant_commutes_with_ring_map_root_height_bounds_3 _ index_type_b_index_type_construction).symm
    obtain ⟨-, hnp, uniform_height_bound_for_large_k, hwp⟩ := constructed_polynomial_monic_degree_properties monic_homogeneous
    obtain ⟨-, h_witt_2, -, h_witt_vector_2⟩ := main_rank_conjecture_holds a N (𝓞 F) (eval_substitute index_type_b_index_type_construction) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_constant_coeff.comp σ) hN1 (by rw [point_map_eval]; exact uniform_height_bound_for_large_k)
    rw [point_map_eval] at h_witt_2 h_witt_vector_2
    have h_intro_26 : N < p := lt_of_le_of_lt (n_leq_bound_upper h_nonvanishing.a1) hkp
    by_contra hni
    rw [monic_homogeneous.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, rational_in_zmultiples_implies_zero, hg0⟩ := hni fun h1 => by
      have := monic_homogeneous.deg; rw [h1, natDegree_one] at this; omega
    have hfac : map_aeval_to_polynomial (reduce_mod_p_witt σ index_type_b_index_type_construction) = map_aeval_to_polynomial f * map_aeval_to_polynomial g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨gcd_ne_zero, p_j_eq_two_false⟩ := hp valuation_factor_preservation_result (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ (map_aeval_to_polynomial f) (map_aeval_to_polynomial g) hfac (hf.map _) (hg.map _)
      (by unfold map_aeval_to_polynomial; rw [hf.natDegree_map]; omega) (by unfold map_aeval_to_polynomial; rw [hg.natDegree_map]; omega) hnp h_intro_26 hwp
    rcases p_j_eq_two_false with ⟨u, w, hu, hw', hR, kernel_nonzero⟩ | ⟨x, y, hx, hy, hxy, kernel_nonzero⟩
    · have := h_witt_2 gcd_ne_zero u w hu hw' hR kernel_nonzero; omega
    · have := h_witt_vector_2 x y hx hy hxy kernel_nonzero; omega

end bounded_height_framework.algebraic_number_theory_minkowski

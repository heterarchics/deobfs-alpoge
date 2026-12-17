import Proofs.derivative_resultant_properties
import Proofs.homogenize_dehomogenize_poly
import Proofs.counting_function_homogeneity

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def helper_nat_expression (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + dimension_bound_upper a N) *
      (house_bound_coefficient_root_height_bounds_3 a N + (3 * N + 1) * (3 * a * N + 1) + dimension_bound_upper a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + dimension_bound_lower a N) *
      (house_bound_coefficient_root_height_bounds_3 a N + (2 * N + 1) * (2 * a * N + 1) + dimension_bound_lower a N + 3)

theorem discriminant_commutes_with_ring_map_root_height_bounds_3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    eval_substitute (G.map (MvPolynomial.map φ)) = (eval_substitute G).map (mapRingHom φ) := by
  unfold eval_substitute
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

theorem constructed_polynomial_monic_degree_properties {K : Type} [Field K] {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) :
    (map_aeval_to_polynomial G).Monic ∧ (map_aeval_to_polynomial G).natDegree = N ∧ degree_bound_root_height_bounds_3 N (a * N) (map_aeval_to_polynomial G) ∧ nnreal_weighted_index a (a * N : ℕ) (map_aeval_to_polynomial G) := by
  have hc : ∀ i, (map_aeval_to_polynomial G).coeff i ≠ 0 → i ≤ N ∧ ((map_aeval_to_polynomial G).coeff i).natDegree ≤ a * (N - i) := by
    intro i hi
    have epsilon_bound_v2 : i ≤ N := by
      by_contra h
      exact hi (coeff_eq_zero_of_natDegree_lt (by rw [dehomogenization_nat_degree hG]; omega))
    exact ⟨epsilon_bound_v2, by rw [coeff_extraction_via_alg_hom]; exact dehomogenize_degree_bound (hG.hom i epsilon_bound_v2)⟩
  refine ⟨dehomogenization_monic hG, dehomogenization_nat_degree hG, ⟨(dehomogenization_nat_degree hG).le, fun i => ?_⟩, fun i hi => ?_⟩
  · by_cases h : (map_aeval_to_polynomial G).coeff i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hc i h
      exact h2.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · obtain ⟨h1, h2⟩ := hc i hi
    have : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel h1]
    have h3 : ((map_aeval_to_polynomial G).coeff i).natDegree + a * i ≤ a * N := by omega
    exact_mod_cast h3

theorem bound_scaled_by_degree_exceeds_N {a N d : ℕ} (ha : 1 ≤ a) : N ≤ bound_scaled_by_degree a N d := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold bound_scaled_by_degree bound_upper_root_height_bounds_3
  nlinarith

theorem real_log_inequality (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have hd : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) + n) := by positivity
  have h3 : (2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1) ≤ ((C : ℝ) + m + n + 3) * (1 + Λ) := by
    have : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
    nlinarith
  push_cast
  calc (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1))
      ≤ (d : ℝ) * ((m : ℝ) + n) * (((C : ℝ) + m + n + 3) * (1 + Λ)) := mul_le_mul_of_nonneg_left h3 hd
    _ = _ := by ring

theorem property_preserved_under_field_map {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) :
    monic_homogeneous_degree_condition a N (G.map (MvPolynomial.map f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by rw [Polynomial.coeff_map]; exact (hG.hom i hi).map f

theorem main_result_with_hypotheses_root_height_bounds_3 (hb : main_rank_conjecture) (hs : height_log_bound_property) (hr : rank_preservation_statement) (hk : irreducible_separability_statement_root_height_bounds_3_2) (hw : valuation_factor_preservation) :
    p_adic_irreducibility_statement helper_nat_expression := by
  have h0 := irreducible_wronskian_coprimality
  have hp := factorization_derivative_nonvanishing
  intro a N d F _ _ hd index_type_b_index_type_construction α₁ β₁ h_aux_5 Λ hΛ h_ring h_nonvanishing_3 height_zero_one_bound power_series_homogenized_eval
  have hN1 : 1 ≤ N := by have := h_nonvanishing_3.N2; omega
  have hC : 1 ≤ house_bound_coefficient_root_height_bounds_3 a N := Nat.succ_le_of_lt (by unfold house_bound_coefficient_root_height_bounds_3; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (house_bound_coefficient_root_height_bounds_3 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ house_bound_coefficient_root_height_bounds_3 a N); linarith
  obtain ⟨hs_result, h_power_series_eval⟩ := hs a N F index_type_b_index_type_construction Λ hΛ h_ring power_series_homogenized_eval
  obtain ⟨h_extend_r, h_root_height_bound_3, h_root_height_bound_2, root_height_bound_2⟩ := hr d F hd _ _ (big_matrix_root_height_bounds_3 a N (eval_substitute index_type_b_index_type_construction)) _ hl hs_result
  obtain ⟨lie_algebra_polynomial_separation, h_separation_2, h_separation_4, polynomial_separation⟩ := hr d F hd _ _ (small_matrix a N (eval_substitute index_type_b_index_type_construction)) _ hl h_power_series_eval
  have h_monic_hom : monic_homogeneous_degree_condition a N (lift_to_field index_type_b_index_type_construction) := h_ring.alg_hom_congruence (algebraMap (𝓞 F) F)
  have h_option_equiv_eq : (eval_substitute index_type_b_index_type_construction).map (mapRingHom (algebraMap (𝓞 F) F)) = map_aeval_to_polynomial (lift_to_field index_type_b_index_type_construction) := (discriminant_commutes_with_ring_map_root_height_bounds_3 _ index_type_b_index_type_construction).symm
  obtain ⟨isderm_implies_homogeneity, log_lead_exists, hbF, -⟩ := constructed_polynomial_monic_degree_properties h_monic_hom
  have property_preserved_map := property_preserved_under_field_map (algebraMap F (AlgebraicClosure F)) h_monic_hom
  have h_irred_preserved := dehomogenization_preserves_irreducibility property_preserved_map h_nonvanishing_3.irreducible_of_monic_mod_maximal
  have alg_hom_linear_form_eq : map_aeval_to_polynomial ((lift_to_field index_type_b_index_type_construction).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (map_aeval_to_polynomial (lift_to_field index_type_b_index_type_construction)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := discriminant_commutes_with_ring_map_root_height_bounds_3 _ _
  rw [alg_hom_linear_form_eq] at h_irred_preserved
  obtain ⟨coefficients_result, h_homogeneity_result⟩ := h0 hk F N (map_aeval_to_polynomial (lift_to_field index_type_b_index_type_construction)) isderm_implies_homogeneity log_lead_exists hN1 h_irred_preserved
  obtain ⟨h_obtained_3, -, h_eval_sub, -⟩ := hb a N (𝓞 F) (eval_substitute index_type_b_index_type_construction) F (algebraMap (𝓞 F) F) hN1 (by rw [h_option_equiv_eq]; exact hbF)
  rw [h_option_equiv_eq] at h_obtained_3 h_eval_sub
  have finrank_submodule_x := h_obtained_3 fun u w hu _ hR => coefficients_result u w hu.1 hR
  have h_lt_bound := h_eval_sub fun x y _ hy hxy => h_homogeneity_result x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_extend_r * lie_algebra_polynomial_separation, mul_ne_zero h_root_height_bound_3 h_separation_2, ?_, ?_⟩
  · calc negation_vector (h_extend_r * lie_algebra_polynomial_separation) ≤ negation_vector h_extend_r + negation_vector lie_algebra_polynomial_separation := height_bound_monomial_system.log_height_mul_le_add_gaussian_theta_transformations_3 _ _
      _ ≤ _ := add_le_add (h_root_height_bound_2.trans (real_log_inequality _ _ _ _ Λ hΛ hC)) (h_separation_4.trans (real_log_inequality _ _ _ _ Λ hΛ hC))
      _ = (helper_nat_expression a N d : ℝ) * (1 + Λ) := by unfold helper_nat_expression; push_cast; ring
  · intro p _ σ h_mul_ne_zero_2 hkp
    have energy_eq : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p E).mp h)
    have rR := root_height_bound_2 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_constant_coeff.comp σ) (energy_eq h_extend_r fun h => h_mul_ne_zero_2 (dvd_mul_of_dvd_left h lie_algebra_polynomial_separation))
    have multiply_by_function_linear_map := polynomial_separation (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_constant_coeff.comp σ) (energy_eq lie_algebra_polynomial_separation fun h => h_mul_ne_zero_2 (dvd_mul_of_dvd_right h h_extend_r))
    have monic_homogeneous : monic_homogeneous_degree_condition a N (reduce_mod_p_witt σ index_type_b_index_type_construction) := by rw [witt_map_commutes_with_polynomial_map]; exact h_ring.alg_hom_congruence _
    have point_map_eval : (eval_substitute index_type_b_index_type_construction).map (mapRingHom (witt_vector_constant_coeff.comp σ)) = map_aeval_to_polynomial (reduce_mod_p_witt σ index_type_b_index_type_construction) := by
      rw [witt_map_commutes_with_polynomial_map]; exact (discriminant_commutes_with_ring_map_root_height_bounds_3 _ index_type_b_index_type_construction).symm
    obtain ⟨-, hnp, uniform_height_bound_for_large_k, hwp⟩ := constructed_polynomial_monic_degree_properties monic_homogeneous
    obtain ⟨-, h_witt_2, -, h_witt_vector_3⟩ := hb a N (𝓞 F) (eval_substitute index_type_b_index_type_construction) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_constant_coeff.comp σ) hN1 (by rw [point_map_eval]; exact uniform_height_bound_for_large_k)
    rw [point_map_eval] at h_witt_2 h_witt_vector_3
    have h_intro_36 : N < p := lt_of_le_of_lt (bound_scaled_by_degree_exceeds_N h_nonvanishing_3.a1) hkp
    by_contra hni
    rw [monic_homogeneous.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, rational_in_zmultiples_implies_zero, hg0⟩ := hni fun h1 => by
      have := monic_homogeneous.deg; rw [h1, natDegree_one] at this; omega
    have hfac : map_aeval_to_polynomial (reduce_mod_p_witt σ index_type_b_index_type_construction) = map_aeval_to_polynomial f * map_aeval_to_polynomial g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨gcd_ne_zero, p_j_eq_two_false⟩ := hp hw (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ (map_aeval_to_polynomial f) (map_aeval_to_polynomial g) hfac (hf.map _) (hg.map _)
      (by unfold map_aeval_to_polynomial; rw [hf.natDegree_map]; omega) (by unfold map_aeval_to_polynomial; rw [hg.natDegree_map]; omega) hnp h_intro_36 hwp
    rcases p_j_eq_two_false with ⟨u, w, hu, hw', hR, kernel_nonzero⟩ | ⟨x, y, hx, hy, hxy, kernel_nonzero⟩
    · have := h_witt_2 gcd_ne_zero u w hu hw' hR kernel_nonzero; omega
    · have := h_witt_vector_3 x y hx hy hxy kernel_nonzero; omega

end bounded_height_framework.D

import Proofs.number_field_height_descent_2
import Proofs.hilbert_irreducibility_degree
import Proofs.resultant_degree_bounds_2
import Proofs.scaled_derivative_height
import Proofs.witt_vector_evaluation_3
import Proofs.height_growth_factorial
import Proofs.minkowski_rank_instance

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField Polynomial entropy_decomposition_determinant scaled_derivative_height_bounds
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open D (sylvester_matrix_root_height_bounds_3 shifted_monomial_family sylvester_matrix_map common_divisor_degree_rank_bound gcd_degree_rank_lower_bound)
open height_bound_monomial_system (log_house)
open algebraic_number_theory_minkowski (instance_algebraic_number_theory_minkowski_2)

theorem resultant_coefficient_bound_holds_number_field_height_descent : resultant_degree_bounds := main_result_via_degree_bound opaque_theorem_7

theorem common_denominator_for_polynomials_exists : common_factor_discriminant := by
  intro n N F _ _ A B L h_poly_coeff_nonneg hAn h_polarization hA hB hR
  classical
  have hz : log_house (0 : 𝓞 F) = 0 := by simp [log_house, house]
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left _ _)) (hA 0)
  set M := sylvester_matrix_root_height_bounds_3 n A.natDegree A B with hM
  have hMb : ∀ i j, log_house (M i j) ≤ L := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hM, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_left]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hA _
      · rw [hz]; exact hL
    | right j =>
      simp only [hM, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_right]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hB _
      · rw [hz]; exact hL
  obtain ⟨E₁, h_approx_condition, hl₁, hK₁⟩ := instance_algebraic_number_theory_minkowski_2 F _ _ M L hL hMb
  set M₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => A.coeff A.natDegree with h_continuous_bound
  obtain ⟨E₂, h_prob_indep_bound, hl₂, hK₂⟩ := instance_algebraic_number_theory_minkowski_2 F 1 1 M₀ L hL fun _ _ => hA _
  have inj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨E₁ * E₂, mul_ne_zero h_approx_condition h_prob_indep_bound, ?_, fun K _ φ hE => ?_⟩
  · have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : ((n + A.natDegree : ℕ) : ℝ) ≤ 2 * n := by
      have : (A.natDegree : ℝ) ≤ n := by exact_mod_cast hAn
      push_cast; linarith
    have hm0 : (0 : ℝ) ≤ ((n + A.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((n + A.natDegree : ℕ) : ℝ) = m at hl₁ hm hm0
    have g₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + m + 1 by positivity)
    have g₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    have scaled_bound_lower : 0 ≤ (n : ℝ) * L := mul_nonneg quadratic_form_real_part_nonnegativity hL
    have b₁ : L + Real.log (m + m + 1) ≤ 4 * (n + 1) * (1 + L) := by nlinarith
    have b₂ : L + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ 4 * (n + 1) * (1 + L) := by
      push_cast at g₂ ⊢; nlinarith
    have c₁ : log_house E₁ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₁.trans (mul_le_mul_of_nonneg_left b₁ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have c₂ : log_house E₂ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₂.trans (mul_le_mul_of_nonneg_left b₂ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
    have e : (0 : ℝ) ≤ (n + 1) ^ 2 * (1 + L) := by positivity
    calc log_house (E₁ * E₂) ≤ log_house E₁ + log_house E₂ := height_mul_le_add_height_bounds_and_polynomial_evaluation _ _
      _ ≤ 32 * ((n + 1) ^ 2 * (1 + L)) := by linarith
      _ ≤ 50 * (n + 1) ^ 2 * (1 + L) := by linarith
  · rw [map_mul] at hE
    have hlc : φ (A.coeff A.natDegree) ≠ 0 := by
      intro h0
      have hr := hK₂ K φ (right_ne_zero_of_mul hE)
      have house_zero_eq_zero_house_function_and_theta_polynomials : M₀.map φ = 0 := by
        ext i j
        simp only [h_continuous_bound, Matrix.map_apply, Matrix.of_apply, h0, Matrix.zero_apply]
      have hunit : IsUnit (M₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ inj).2 (leadingCoeff_ne_zero.2 h_poly_coeff_nonneg))
      rw [house_zero_eq_zero_house_function_and_theta_polynomials, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have total_coeff_degree : (A.map φ).natDegree = A.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
    have kernel_nonzero : A.map φ ≠ 0 := fun h0 => hlc (by rw [← coeff_map, h0, coeff_zero])
    refine ⟨kernel_nonzero, fun h h₁ h₂ => ?_⟩
    have k₁ := common_divisor_degree_rank_bound (e := n) total_coeff_degree.le kernel_nonzero (natDegree_map_le.trans h_polarization) h₁ h₂
    have k₂ := gcd_degree_rank_lower_bound (e := n) (φ := B.map (algebraMap (𝓞 F) F))
      (natDegree_map_eq_of_injective inj A) ((Polynomial.map_ne_zero_iff inj).2 h_poly_coeff_nonneg) (natDegree_map_le.trans h_polarization)
    have k₃ := hR _ (gcd_dvd_right _ _) (gcd_dvd_left _ _)
    have k₄ := hK₁ K φ (left_ne_zero_of_mul hE)
    rw [hM, sylvester_matrix_map, sylvester_matrix_map] at k₄
    omega

open irreducibility_height_bounds.irreducibility_preservation_mod_p system_height_transfer in
theorem hilbert_irreducibility_main_irreducibility_height_bounds : irreducibility_preservation_mod_p := by
  have h0 := D.irreducible_wronskian_coprimality
  have hp := D.factorization_derivative_nonvanishing
  intro a N F _ _ index_type_b_index_type_construction Λ ha hN coeff_zero_ne hB hirr
  have hΛ : 0 ≤ Λ := hB.nonneg_s
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.house_bound_coefficient_root_height_bounds_3 a N := Nat.succ_le_of_lt (by unfold D.house_bound_coefficient_root_height_bounds_3; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.house_bound_coefficient_root_height_bounds_3 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.house_bound_coefficient_root_height_bounds_3 a N); linarith
  have special_eigenvector : D.eval_substitute (system_height_transfer.scaled_polynomial a N index_type_b_index_type_construction) = index_type_b_index_type_construction := homogeneous_construction_inverse coeff_zero_ne.deg.le coeff_zero_ne.wt
  obtain ⟨hs_result, h_power_series_eval⟩ := D.height_log_bound_holds_unconditionally a N F (system_height_transfer.scaled_polynomial a N index_type_b_index_type_construction) Λ hΛ (homogeneous_construction_is_monic coeff_zero_ne) (hB.scaled_polynomial a N)
  rw [special_eigenvector] at hs_result h_power_series_eval
  obtain ⟨h_extend_r, h_root_height_bound_3, h_root_height_bound_2, root_height_bound⟩ := instance_algebraic_number_theory_minkowski_2 F _ _ (D.big_matrix_root_height_bounds_3 a N index_type_b_index_type_construction) _ hl hs_result
  obtain ⟨lie_algebra_polynomial_separation, h_separation, h_separation_3, polynomial_separation⟩ := instance_algebraic_number_theory_minkowski_2 F _ _ (D.small_matrix a N index_type_b_index_type_construction) _ hl h_power_series_eval
  have h_option_equiv_eq := coeff_zero_ne.map (algebraMap (𝓞 F) F)
  obtain ⟨coefficients_result, h_homogeneity_result⟩ := h0 D.irreducible_separability_statement_root_height_bounds_3_3 F N (up index_type_b_index_type_construction) h_option_equiv_eq.monic h_option_equiv_eq.deg hN1 hirr
  obtain ⟨h_obtained_3, -, h_eval_sub, -⟩ := D.main_rank_conjecture_holds a N (𝓞 F) index_type_b_index_type_construction F (algebraMap (𝓞 F) F) hN1 (hilbert_irreducibility_from_degree_bound h_option_equiv_eq)
  have finrank_submodule_x := h_obtained_3 fun u w hu _ hR => coefficients_result u w hu.1 hR
  have h_lt_bound_2 := h_eval_sub fun x y _ hy hxy => h_homogeneity_result x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_extend_r * lie_algebra_polynomial_separation, mul_ne_zero h_root_height_bound_3 h_separation, ?_, ?_⟩
  · have bool_flag_fin4 := fun m n => D.real_log_inequality 1 m n _ Λ hΛ hC
    simp only [Nat.cast_one, one_mul] at bool_flag_fin4
    calc log_house (h_extend_r * lie_algebra_polynomial_separation) ≤ log_house h_extend_r + log_house lie_algebra_polynomial_separation := height_mul_le_add_height_bounds_and_polynomial_evaluation _ _
      _ ≤ _ := add_le_add (h_root_height_bound_2.trans (bool_flag_fin4 _ _)) (h_separation_3.trans (bool_flag_fin4 _ _))
      _ = (D.helper_nat_expression a N 1 : ℝ) * (1 + Λ) := by unfold D.helper_nat_expression; push_cast; ring
      _ ≤ lift_to_extended_index a N 1 ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold lift_to_extended_index
          exact_mod_cast degree_bound_polynomial_growth (d := 1) ha hN
  · intro p _ φ h_mul_ne_zero h_intro_26
    rw [map_mul] at h_mul_ne_zero
    have rR := root_height_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φ (left_ne_zero_of_mul h_mul_ne_zero)
    have multiply_by_function_linear_map := polynomial_separation (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φ (right_ne_zero_of_mul h_mul_ne_zero)
    have point_map_eval := coeff_zero_ne.map φ
    obtain ⟨-, h_witt_2, -, h_witt_vector_2⟩ := D.main_rank_conjecture_holds a N (𝓞 F) index_type_b_index_type_construction (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φ hN1 (hilbert_irreducibility_from_degree_bound point_map_eval)
    by_contra hni
    rw [point_map_eval.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, rational_in_zmultiples_implies_zero, hg0⟩ := hni fun h1 => by
      have := point_map_eval.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨gcd_ne_zero, p_j_eq_two_false⟩ := hp D.valuation_factor_preservation_result (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      point_map_eval.deg h_intro_26 (hilbert_irreducibility_field point_map_eval)
    rcases p_j_eq_two_false with ⟨u, w, hu, hw', hR, kernel_nonzero⟩ | ⟨x, y, hx, hy, hxy, kernel_nonzero⟩
    · have := h_witt_2 gcd_ne_zero u w hu hw' hR kernel_nonzero; omega
    · have := h_witt_vector_2 x y hx hy hxy kernel_nonzero; omega

theorem good_reduction_at_v_number_field_height_descent : good_reduction_at_v_height_valuation_decomposition := by
  intro a N l F _ _ index_type_b_index_type_construction m0 z Λ L hS hD hirr hB hl hm0 norm_nonneg_z hz2 hx0 hw0 h_intro_var_3 hdisc hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h_norm_nonzero : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have l_pos : 0 ≤ L := (height_bound_monomial_system.height_nonneg_height_bounds_and_polynomial_evaluation _).trans norm_nonneg_z
  obtain ⟨b_lt_h, hBD, h_bound_ge⟩ := height_bound_triple_consequence hS hB hl ha hN
  have h_total_degree_bound_3 : (derivative index_type_b_index_type_construction).natDegree ≤ N := (natDegree_derivative_le _).trans (by rw [hS.deg]; omega)
  obtain ⟨auxiliary_result, h_chart_def⟩ := resultant_coefficient_bound_holds_number_field_height_descent a N F index_type_b_index_type_construction (derivative index_type_b_index_type_construction) (2 * Λ + lift_to_extended_index a N 1) ha hN hS h_total_degree_bound_3
    (derivative_coeff_natDegree_bound_scaled_derivative_height_bounds hS) h_bound_ge hBD
  obtain ⟨h_choice_2, hBc⟩ := resultant_coefficient_bound_holds_number_field_height_descent a N F index_type_b_index_type_construction (scaled_derivative_minus_D l index_type_b_index_type_construction) (2 * Λ + lift_to_extended_index a N 1) ha hN hS
    (scaled_derivative_minus_D_natDegree_le_N hS l) (scaled_derivative_minus_D_coeff_bound hS l) h_bound_ge b_lt_h
  obtain ⟨A, ha_def_2⟩ : ∃ A, A = poly_resultant index_type_b_index_type_construction (derivative index_type_b_index_type_construction) := ⟨_, rfl⟩
  obtain ⟨B, b_def⟩ : ∃ B, B = poly_resultant index_type_b_index_type_construction (scaled_derivative_minus_D l index_type_b_index_type_construction) := ⟨_, rfl⟩
  obtain ⟨good_covering_of_matrices, h_anti_deriv⟩ : ∃ good_covering_of_matrices : ℝ, good_covering_of_matrices = lift_to_extended_index a N 1 ^ 4 * (1 + (2 * Λ + lift_to_extended_index a N 1)) := ⟨_, rfl⟩
  rw [← ha_def_2] at auxiliary_result h_chart_def
  rw [← b_def] at h_choice_2 hBc
  rw [← h_anti_deriv] at h_chart_def hBc
  have h_choice_5 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      A.map ψ = poly_resultant (index_type_b_index_type_construction.map (mapRingHom ψ)) (derivative (index_type_b_index_type_construction.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [ha_def_2, resultant_map_commutes_scaled_derivative_height_bounds ψ hS.monic, derivative_map]
  have h_poly_exists_4 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      B.map ψ = poly_resultant (index_type_b_index_type_construction.map (mapRingHom ψ))
        ((l : K[X][X]) * derivative (index_type_b_index_type_construction.map (mapRingHom ψ)) - D.coeff_derivative_sum (index_type_b_index_type_construction.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [b_def, resultant_map_commutes_scaled_derivative_height_bounds ψ hS.monic, scaled_derivative_minus_D_map]
    rfl
  have h_poly_coeff_nonneg : A ≠ 0 := by
    intro h
    have e := h_choice_5 F (algebraMap (𝓞 F) F)
    rw [h, Polynomial.map_zero] at e
    exact hD.ne e.symm
  obtain ⟨weighted_finsupp_sum_def, fourier_parity, h_tuple_2, common_denom_result⟩ := common_denominator_for_polynomials_exists (a * N ^ 2) N F A B good_covering_of_matrices h_poly_coeff_nonneg auxiliary_result h_choice_2 h_chart_def hBc (by
    intro h h1 h2
    have e1 := h_choice_5 F (algebraMap (𝓞 F) F)
    have e2 := h_poly_exists_4 F (algebraMap (𝓞 F) F)
    rw [e1] at h1
    rw [e2] at h2
    have key : h.natDegree + N < (poly_resultant (index_type_b_index_type_construction.map (mapRingHom (algebraMap (𝓞 F) F)))
        (derivative (index_type_b_index_type_construction.map (mapRingHom (algebraMap (𝓞 F) F))))).natDegree := hD.R h h1 h2
    rw [← e1, natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 F) F)] at key
    exact key)
  obtain ⟨E2, implies_euclidean_plane, e2_exists, h_irred_bound⟩ := hilbert_irreducibility_main_irreducibility_height_bounds a N F index_type_b_index_type_construction Λ ha hN hS hB hirr
  obtain ⟨complexified_derivative_map, h_derivative_extension⟩ : ∃ complexified_derivative_map : 𝓞 F,
      complexified_derivative_map = ∑ j ∈ Finset.range (a * N ^ 2 + 1), A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j)) := ⟨_, rfl⟩
  have z_ne_zero : algebraMap (𝓞 F) F (z 2) ≠ 0 := fun h =>
    hw0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  have h_d_ne_zero_2 : complexified_derivative_map ≠ 0 := by
    intro h
    have e := weighted_sum_eval_identity (algebraMap (𝓞 F) F) A auxiliary_result (2 * N) (z 0) (z 2) z_ne_zero
    rw [← h_derivative_extension, h, map_zero, h_choice_5 F (algebraMap (𝓞 F) F)] at e
    rcases mul_eq_zero.1 e.symm with h1 | h1
    · exact pow_ne_zero _ z_ne_zero h1
    · exact hdisc h1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1 : lift_to_extended_index a N 1 = 30 * ((a : ℝ) * N ^ 2) := by unfold lift_to_extended_index; push_cast; ring
  have h_anti_derivation : good_covering_of_matrices = (30 * ((a : ℝ) * N ^ 2)) ^ 4 * (1 + (2 * Λ + 30 * ((a : ℝ) * N ^ 2))) := by rw [h_anti_deriv, hb1]
  have h_anti_derivation_nonneg : 0 ≤ good_covering_of_matrices := by rw [h_anti_derivation]; exact mul_nonneg (by positivity) (by positivity)
  have log_eq_real : log_house (z 2) ≤ L := by nlinarith [height_bound_monomial_system.height_nonneg_height_bounds_and_polynomial_evaluation (z 2)]
  have log_height_bound_2 : ∀ j ∈ Finset.range (a * N ^ 2 + 1),
      log_house (A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j))) ≤ good_covering_of_matrices + ((a : ℝ) * N ^ 2) * L := by
    intro j hj
    have hj' : j ≤ a * N ^ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := height_mul_le_add_height_bounds_and_polynomial_evaluation (A.coeff j * z 0 ^ j) (z 2 ^ (2 * N * (a * N ^ 2 - j)))
    have h2 := height_mul_le_add_height_bounds_and_polynomial_evaluation (A.coeff j) (z 0 ^ j)
    have h3 := pow_subadditive (z 0) j
    have h4 := pow_subadditive (z 2) (2 * N * (a * N ^ 2 - j))
    have h5 := h_chart_def j
    have hcast : ((2 * N * (a * N ^ 2 - j) : ℕ) : ℝ) * log_house (z 2) =
        ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * log_house (z 2)) := by push_cast; ring
    have reduction_coordinate_height_dichotomy : ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * log_house (z 2)) ≤ ((a * N ^ 2 - j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _)
    have h7 : (j : ℝ) * log_house (z 0) ≤ j * L := mul_le_mul_of_nonneg_left norm_nonneg_z (Nat.cast_nonneg _)
    have z_sub_x_ne_zero : ((a * N ^ 2 - j : ℕ) : ℝ) * L + (j : ℝ) * L = ((a : ℝ) * N ^ 2) * L := by
      rw [Nat.cast_sub hj']; push_cast; ring
    linarith
  have h_log_house_bound_13 : log_house complexified_derivative_map ≤ good_covering_of_matrices + ((a : ℝ) * N ^ 2) * L + ((a : ℝ) * N ^ 2 + 1) := by
    have corollary_Q : 0 ≤ good_covering_of_matrices + ((a : ℝ) * N ^ 2) * L := by positivity
    have := D.log_house_sum_bound _ _ corollary_Q log_height_bound_2
    rw [Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at this
    rw [h_derivative_extension]
    exact this
  have h_c_sq_bound : (4 : ℝ) ≤ (a : ℝ) * N ^ 2 := by nlinarith
  have hfin := exp_sum_inequality (e := 1) h_c_sq_bound le_rfl h_norm_nonzero l_pos h_anti_derivation
  simp only [mul_one, one_mul] at hfin
  push_cast at h_tuple_2
  refine ⟨weighted_finsupp_sum_def * E2 * (z 0 * (z 2 * (m0 * complexified_derivative_map))),
    mul_ne_zero (mul_ne_zero fourier_parity implies_euclidean_plane) (mul_ne_zero hx0 (mul_ne_zero hw0 (mul_ne_zero h_intro_var_3 h_d_ne_zero_2))), ?_, ?_⟩
  · rw [hb1] at e2_exists ⊢
    linarith [height_mul_le_add_height_bounds_and_polynomial_evaluation (weighted_finsupp_sum_def * E2) (z 0 * (z 2 * (m0 * complexified_derivative_map))), height_mul_le_add_height_bounds_and_polynomial_evaluation weighted_finsupp_sum_def E2, height_mul_le_add_height_bounds_and_polynomial_evaluation (z 0) (z 2 * (m0 * complexified_derivative_map)),
      height_mul_le_add_height_bounds_and_polynomial_evaluation (z 2) (m0 * complexified_derivative_map), height_mul_le_add_height_bounds_and_polynomial_evaluation m0 complexified_derivative_map]
  · intro p _ σ h_mem_filter_snd h_intro_26
    obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓞 F →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, ψ = (D.witt_vector_constant_coeff (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp σ := ⟨_, rfl⟩
    have psi_eq_aeval : ∀ u, ψ u = D.witt_vector_constant_coeff (σ u) := fun u => by rw [hψ]; rfl
    have hM : ψ (weighted_finsupp_sum_def * E2 * (z 0 * (z 2 * (m0 * complexified_derivative_map)))) ≠ 0 := by
      rw [psi_eq_aeval]; exact (h_mem_filter_snd.map D.witt_vector_constant_coeff).ne_zero
    simp only [map_mul, mul_ne_zero_iff] at hM
    obtain ⟨⟨h_first_pair, h_witness_31⟩, h_last_12, h_tendsto_5, h_epsilon_bound_3, derivative_property⟩ := hM
    obtain ⟨aeval_psi_eq_aeval_cone_gen, h_range_iff⟩ := common_denom_result (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ψ h_first_pair
    have point_map_eval : (index_type_b_index_type_construction.map (mapRingHom σ)).map (mapRingHom (D.witt_vector_constant_coeff (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) = index_type_b_index_type_construction.map (mapRingHom ψ) := by
      rw [hψ]; exact map_map_composition_scaled_derivative_height_bounds σ _ index_type_b_index_type_construction
    refine ⟨height_bound_preserved_under_map σ hS, ?_, ?_, ?_, psi_eq_aeval _ ▸ h_last_12, psi_eq_aeval _ ▸ h_tendsto_5, psi_eq_aeval _ ▸ h_epsilon_bound_3, ?_⟩
    · rw [point_map_eval]
      exact ⟨ha, hN, height_bound_preserved_under_map ψ hS, by rw [← h_choice_5 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ψ]; exact aeval_psi_eq_aeval_cone_gen,
        fun h h1 h2 => by rw [← h_choice_5 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ψ] at h1 ⊢; rw [← h_poly_exists_4 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ψ] at h2; exact h_range_iff h h1 h2⟩
    · rw [point_map_eval]; exact h_irred_bound p ψ h_witness_31 h_intro_26
    · rw [point_map_eval, ← h_choice_5 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ψ, ← psi_eq_aeval, ← psi_eq_aeval]
      have e := weighted_sum_eval_identity ψ A auxiliary_result (2 * N) (z 0) (z 2) h_tendsto_5
      rw [← h_derivative_extension] at e
      intro h0
      apply derivative_property
      rw [e, h0, mul_zero]
    · intro q
      rw [commutation_map_ring_hom_holds a N (𝓞 F) (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) σ index_type_b_index_type_construction m0 q, show (fun i => σ (z i)) = σ ∘ z from rfl,
        ← mvPolynomial_eval_map_commutes, hrel q, map_zero]

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent

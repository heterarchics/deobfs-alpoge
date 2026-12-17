import Proofs.p_adic_resultant_bounds
import Proofs.bounded_house_polynomial
import Proofs.degree_height_factorization
import Proofs.polynomial_homogenization_2

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def degree_bound_formula_root_height_bound_homogenization_2 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + matrix_col_count_a a N) *
      (house_bound_coefficient_root_height_bounds_3 a N + (3 * N + 1) * (3 * a * N + 1) + matrix_col_count_a a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + matrix_col_count_b a N) *
      (house_bound_coefficient_root_height_bounds_3 a N + (2 * N + 1) * (2 * a * N + 1) + matrix_col_count_b a N + 3)

private theorem N_leq_degree_bound {a N d : ℕ} (ha : 1 ≤ a) : N ≤ total_degree_bound_root_height_bound_homogenization a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold total_degree_bound_root_height_bound_homogenization final_degree_threshold
  nlinarith

private theorem log_bound_by_linear_root_height_bound_homogenization (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

theorem irreducibility_criterion :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_2 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      monic_homogeneous_coeff_structure a N index_type_b_index_type_construction → matrix_step_function_data_structure a N (map_poly_to_base_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_2.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ bounded_height_framework.negation_vector E ≤ degree_bound_formula_root_height_bound_homogenization_2 a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ E →
            total_degree_bound_root_height_bound_homogenization a N d < p →
          Irreducible (map_poly_via_witt_vectors σ index_type_b_index_type_construction) := by
  intro a N d F _ _ hd index_type_b_index_type_construction α₁ β₁ h_aux_2 Λ hΛ h_ring_2 h_nonvanishing _ power_series_homogenized_eval
  have hN1 : 1 ≤ N := by have := h_nonvanishing.N2; omega
  have hC : 1 ≤ house_bound_coefficient_root_height_bounds_3 a N := Nat.succ_le_of_lt (by unfold house_bound_coefficient_root_height_bounds_3; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (house_bound_coefficient_root_height_bounds_3 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ house_bound_coefficient_root_height_bounds_3 a N); linarith
  obtain ⟨hs_result, h_power_series_eval⟩ := main_height_bound_theorem_root_height_bound_homogenization_2 a N F index_type_b_index_type_construction Λ hΛ h_ring_2 power_series_homogenized_eval
  obtain ⟨h_extend_r, h_root_height_bound_2, h_root_height_bound, root_height_bound⟩ := nonzero_integer_rank_preservation d F hd _ _
    (block_matrix_construction_a a N (reindex_to_univariate index_type_b_index_type_construction)) _ hl hs_result
  obtain ⟨lie_algebra_polynomial_separation, h_separation, h_separation_3, polynomial_separation⟩ := nonzero_integer_rank_preservation d F hd _ _
    (block_matrix_construction_b a N (reindex_to_univariate index_type_b_index_type_construction)) _ hl h_power_series_eval
  have h_monic_hom : monic_homogeneous_degree_condition a N (map_poly_to_base_field index_type_b_index_type_construction) := condition_aN_implies_monic_after_map h_ring_2 (algebraMap (𝓞 F) F)
  have h_option_equiv_eq : (reindex_to_univariate index_type_b_index_type_construction).map (mapRingHom (algebraMap (𝓞 F) F)) =
      heights_valuations_kahler.alg_hom_option_elim (map_poly_to_base_field index_type_b_index_type_construction) := (reindex_commutes_with_ring_map _ index_type_b_index_type_construction).symm
  obtain ⟨isderm_implies_homogeneity, log_lead_exists, hbF, -⟩ := monic_polynomial_properties h_monic_hom
  have hirr := irreducible_of_hG_condition (monic_condition_map_field_hom (algebraMap F (AlgebraicClosure F)) h_monic_hom)
      h_nonvanishing.irreducible_of_monic_mod_maximal
  rw [show heights_valuations_kahler.alg_hom_option_elim _ = _ from reindex_commutes_with_ring_map _ _] at hirr
  obtain ⟨coefficients_result, h_homogeneity_result⟩ := irreducible_polynomial_factorization_property F N _ isderm_implies_homogeneity log_lead_exists hN1 hirr
  obtain ⟨h_obtained, -, h_eval_sub, -⟩ := rank_bounds_main_theorem a N (𝓞 F) (reindex_to_univariate index_type_b_index_type_construction) F
    (algebraMap (𝓞 F) F) hN1 (by rw [h_option_equiv_eq]; exact hbF)
  rw [h_option_equiv_eq] at h_obtained h_eval_sub
  have finrank_submodule_x := h_obtained fun u w hu _ hR => coefficients_result u w hu.1 hR
  have h_lt_bound := h_eval_sub fun x y _ hy hxy => h_homogeneity_result x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_extend_r * lie_algebra_polynomial_separation, mul_ne_zero h_root_height_bound_2 h_separation, ?_, fun p _ σ h_mul_ne_zero hkp => ?_⟩
  · calc bounded_height_framework.negation_vector (h_extend_r * lie_algebra_polynomial_separation) ≤ bounded_height_framework.negation_vector h_extend_r + bounded_height_framework.negation_vector lie_algebra_polynomial_separation := abs_val_submultiplicative _ _
      _ ≤ _ := add_le_add (h_root_height_bound.trans (log_bound_by_linear_root_height_bound_homogenization _ _ _ _ Λ hΛ))
          (h_separation_3.trans (log_bound_by_linear_root_height_bound_homogenization _ _ _ _ Λ hΛ))
      _ = (degree_bound_formula_root_height_bound_homogenization_2 a N d : ℝ) * (1 + Λ) := by unfold degree_bound_formula_root_height_bound_homogenization_2; push_cast; ring
  have energy_eq (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) : (E : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := fun h =>
    hE ((CharP.intCast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p E).mp h)
  have rR := root_height_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_constant_coeff_ring_hom.comp σ) (energy_eq h_extend_r fun h => h_mul_ne_zero (dvd_mul_of_dvd_left h lie_algebra_polynomial_separation))
  have multiply_by_function_linear_map := polynomial_separation (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_constant_coeff_ring_hom.comp σ) (energy_eq lie_algebra_polynomial_separation fun h => h_mul_ne_zero (dvd_mul_of_dvd_right h h_extend_r))
  have group_convolution_form : monic_homogeneous_degree_condition a N (map_poly_via_witt_vectors σ index_type_b_index_type_construction) := by rw [witt_vector_map_composition_root_height_bound_homogenization]; exact condition_aN_implies_monic_after_map h_ring_2 _
  have point_map_eval : (reindex_to_univariate index_type_b_index_type_construction).map (mapRingHom (witt_constant_coeff_ring_hom.comp σ)) = heights_valuations_kahler.alg_hom_option_elim
      (map_poly_via_witt_vectors σ index_type_b_index_type_construction) := by
    rw [witt_vector_map_composition_root_height_bound_homogenization]; exact (reindex_commutes_with_ring_map _ index_type_b_index_type_construction).symm
  obtain ⟨-, hnp, uniform_height_bound_for_large_k, hwp⟩ := monic_polynomial_properties group_convolution_form
  obtain ⟨-, h_witt_2, -, h_witt_vector_2⟩ := rank_bounds_main_theorem a N (𝓞 F) (reindex_to_univariate index_type_b_index_type_construction) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (witt_constant_coeff_ring_hom.comp σ) hN1 (by rw [point_map_eval]; exact uniform_height_bound_for_large_k)
  rw [point_map_eval] at h_witt_2 h_witt_vector_2
  have h_intro_12 : N < p := (N_leq_degree_bound h_nonvanishing.a1).trans_lt hkp
  by_contra hni
  rw [group_convolution_form.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, rational_in_zmultiples_implies_zero, hg0⟩ := hni fun h1 => by
    have := group_convolution_form.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨moller_character_formula, p_j_eq_two_false⟩ := derivative_factorization_dichotomy (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ (heights_valuations_kahler.alg_hom_option_elim f)
      (heights_valuations_kahler.alg_hom_option_elim g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold heights_valuations_kahler.alg_hom_option_elim; rw [hf.natDegree_map]; omega)
    (by unfold heights_valuations_kahler.alg_hom_option_elim; rw [hg.natDegree_map]; omega)
    hnp h_intro_12 hwp
  rcases p_j_eq_two_false with ⟨u, w, hu, hw, hR, kernel_nonzero⟩ | ⟨x, y, hx, hy, hxy, kernel_nonzero⟩
  · have := h_witt_2 moller_character_formula u w hu hw hR kernel_nonzero; omega
  · have := h_witt_vector_2 x y hx hy hxy kernel_nonzero; omega

def combined_counting_function (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem irreducibility_criterion_extended :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_2 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      monic_homogeneous_coeff_structure a N index_type_b_index_type_construction → matrix_step_function_data_structure a N (map_poly_to_base_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_2.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((h_aux_2.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ bounded_height_framework.negation_vector E ≤ (combined_counting_function (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) degree_bound_formula_root_height_bound_homogenization_2) a N d * (1 +
          Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ E →
            total_degree_bound_root_height_bound_homogenization a N d < p →
          irreducible_polynomial_factorization_bound a N (map_poly_via_witt_vectors σ index_type_b_index_type_construction) (witt_constant_coeff_ring_hom (σ α₁)) (witt_constant_coeff_ring_hom (σ β₁)) (h_aux_2.map
              (witt_constant_coeff_ring_hom.comp σ)) := by
  intro a N d F _ _ hd index_type_b_index_type_construction α₁ β₁ h_aux_2 Λ hΛ h_ring_2 h_nonvanishing height_zero_one_bound power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨eval_permuted_u_factorization, h_eval_factorization, h_factor, h_final_component⟩ :=
    main_p_adic_result a N d F hd index_type_b_index_type_construction α₁ β₁ h_aux_2 Λ hΛ h_ring_2 h_nonvanishing height_zero_one_bound power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨Ei, h_eisenstein_data, height_bound_2, obtain_ei⟩ :=
    irreducibility_criterion a N d F hd index_type_b_index_type_construction α₁ β₁ h_aux_2 Λ hΛ h_ring_2 h_nonvanishing height_zero_one_bound power_series_homogenized_eval
  refine ⟨eval_permuted_u_factorization * Ei, mul_ne_zero h_eval_factorization h_eisenstein_data, ?_, fun p _ σ h_mul_ne_zero hkp => ?_⟩
  · calc bounded_height_framework.negation_vector (eval_permuted_u_factorization * Ei) ≤ bounded_height_framework.negation_vector eval_permuted_u_factorization + bounded_height_framework.negation_vector Ei := abs_val_submultiplicative _ _
      _ ≤ _ := add_le_add h_factor height_bound_2
      _ = _ := by simp only [combined_counting_function, Nat.cast_add]; ring
  have is_homogeneous_2 : h_aux_2.IsHomogeneous (a - 1) :=
    homogeneous_reflects_injective_map (IsFractionRing.injective (𝓞 F) F) h_nonvanishing.is_homogeneous_2
  refine ⟨h_nonvanishing.a1, h_nonvanishing.N2, ?_, is_homogeneous_2.map _, obtain_ei p σ (fun h => h_mul_ne_zero (dvd_mul_of_dvd_right h eval_permuted_u_factorization)) hkp,
    h_final_component p σ (fun h => h_mul_ne_zero (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [witt_vector_map_composition_root_height_bound_homogenization]
  exact condition_aN_implies_monic_after_map h_ring_2 _

end multivariate_polynomial_homogeneous.heights_valuations_kahler

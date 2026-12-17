import Proofs.witt_vector_polynomial_3
import Proofs.adic_nullstellensatz_height
import Proofs.witt_vector_height_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial _root_.NumberField bounded_height_framework

theorem main_bound_composition_witt_vector_filtration_2 {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → number_field_smoothness d (index_type_injections N q d) (variable_type_height_and_lattice_definitions N q d) (squared_base_times_linear_param N q t + 1) (d + 1)
      (5 * grand_bound_to_the_eight N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : k_squared_reduction_height_and_lattice_definitions_2) (hP : define_degree_bound_statement) (hD : discriminant_log_bound_height_and_lattice_definitions_2) (hF : define_reduction_predicate cF) (hA : main_existence_statement_witt_vector_filtration_2) :
    strengthened_approximation_property fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd homogeneous_approximation hB T h_infinite_place main_upper_bound_expression y hy c a J hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat height_bound_bilinear main_implication_one_holds_number_theoretic_transfer nonvanishing_log_representation h_log_height_bound_3 log_height_upper_bound_height_bounds_and_monotonicity add_order_eq_n hvol left_kernel_of_one_minus_eps
      hT ξ hξ h_weight_bound_5
  by_contra hcon
  push_neg at hcon
  have moller_column_decomposition : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨supported_by_k, hcR, hdk, main_conjunction_third_group_holds, hgk, total_coeff_degree⟩ := hP N q d t u hN moller_column_decomposition
  obtain ⟨hD0, hD1⟩ := hD F q N homogeneous_approximation
  have transition_matrix_existence : 0 < grand_bound_to_the_eight N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation := ⟨_, rfl⟩
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have norm_le_one_2 : (1 : ℝ) ≤ discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation ≤ J := by
    simp only [← hQ] at left_kernel_of_one_minus_eps
    push_cast at left_kernel_of_one_minus_eps
    exact left_kernel_of_one_minus_eps
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation =
      Q * o + Q * discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation + o + discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation := by rw [ho]; ring
  have h_o_nonneg : 0 ≤ o := by rw [ho]; positivity
  have log_height_bound_2 : (Q : ℝ) ≤ Q * discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation := le_mul_of_one_le_right h_log_height_nonneg_2 norm_le_one_2
  have transc_rank_props : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation :=
      mul_le_mul_of_nonneg_left hD1 h_log_height_nonneg_2
  have hsum : (Q : ℝ) * o + Q * discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation + o + discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation ≤ J := e1 ▸ hJ'
  have discriminant_nonneg : 0 ≤ (Q : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 homogeneous_approximation := mul_nonneg h_log_height_nonneg_2 (by linarith only [norm_le_one_2])
  have h_qo_nonneg : 0 ≤ (Q : ℝ) * o := mul_nonneg h_log_height_nonneg_2 h_o_nonneg
  have ideal_le_lies_over : (Q : ℝ) * o ≤ J := by linarith only [hsum, discriminant_nonneg, h_o_nonneg, norm_le_one_2]
  have hbound_2 : (Q : ℝ) ≤ J := by linarith only [hsum, log_height_bound_2, h_qo_nonneg, h_o_nonneg, norm_le_one_2]
  have scaled_result : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    linarith only [hsum, transc_rank_props, h_qo_nonneg, h_o_nonneg, norm_le_one_2]
  have filtered_submodule_zero : o ≤ J := by linarith only [hsum, h_qo_nonneg, discriminant_nonneg, norm_le_one_2]
  obtain ⟨z, h_lift_growth_bound, M, M₀, pair_element, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd homogeneous_approximation hB T h_infinite_place main_upper_bound_expression y hy c a J hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat height_bound_bilinear main_implication_one_holds_number_theoretic_transfer nonvanishing_log_representation h_log_height_bound_3 log_height_upper_bound_height_bounds_and_monotonicity add_order_eq_n hvol
        (ho ▸ filtered_submodule_zero) hT ξ hξ h_weight_bound_5 hcon
  rw [← ho] at fd
  have h_param_scheme := hO N q d t u hN moller_column_decomposition
  rw [← hQ] at h_param_scheme
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, hσ, h_forall_b_y⟩ := hW d (index_type_injections N q d) (variable_type_height_and_lattice_definitions N q d) (squared_base_times_linear_param N q t + 1) (d + 1)
      (grand_bound_to_the_eight N q d t u) Q Q
    transition_matrix_existence h_param_scheme F hd J z (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t (𝓞 F) homogeneous_approximation h_lift_growth_bound M M₀ pair_element j₁ j₂) select_variable_index (secondary_sequence_with_step N q d t u)
    (node_weight_assignment N q d t c' h') (weighted_sum_sequence N q d t u h') (adic_valuation_splitting z homogeneous_approximation M M₀) hbound_2 scaled_result
        (fun l => ⟨fd.size l, fd.weight l⟩)
    (fun i => ⟨total_coeff_degree _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) h_log_height_nonneg_2).trans ideal_le_lies_over, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.index_to_variable j (by omega)).1, (fd.index_to_variable j (by omega)).2.1,
      (fd.index_to_variable j (by omega)).2.2⟩) fd.ne fd.small
  have matrix_fderiv : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ adic_valuation_splitting z homogeneous_approximation M M₀) → False := fun h1 h2 => h_mem_filter_snd (h1.trans h2)
  have p_not_dvd_m : ¬ (p : ℤ) ∣ M := fun h => matrix_fderiv h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have not_dvd_m0 : ¬ (p : ℤ) ∣ M₀ := fun h => matrix_fderiv h ((dvd_mul_left _ _).mul_right _)
  have det_bound_divisibility : ∀ i f, (σ i (homogeneous_approximation f).det).coeff 0 ≠ 0 := fun i f =>
    height_bound_monomial_system.unit_product_nonzero_constant_coeff (hσ (homogeneous_approximation f).det) (fun h => matrix_fderiv h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN moller_column_decomposition p hkp
      (𝓞 F) σ homogeneous_approximation h_lift_growth_bound M M₀ pair_element j₁ j₂ fd.discriminant_valuation_bound_lex_gamma_valuation_homomorphism fd.nonsingular_implies_nonzero_entry p_not_dvd_m not_dvd_m0 det_bound_divisibility
    c' h' fd.tuple_2 fd.hb
  have hz := h_forall_b_y _ hmem
  have up := height_bound_monomial_system.unit_product_nonzero_constant_coeff (hσ (z index_type_injections.constant_1)) (fun h => matrix_fderiv h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have case_split_complex_function := height_bound_monomial_system.unit_product_nonzero_constant_coeff (hσ (z index_type_injections.g)) (fun h => matrix_fderiv h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have nonunit_shift_preserves_nonunit := height_bound_monomial_system.unit_product_nonzero_constant_coeff (hσ (z index_type_injections.var_four)) (fun h => matrix_fderiv h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, height_bound_monomial_system.ev_frobenius_on_variable] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ =>
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (case_split_complex_function i)))) (pow_ne_zero _ (pow_ne_zero _ (nonunit_shift_preserves_nonunit i)))) hz

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2

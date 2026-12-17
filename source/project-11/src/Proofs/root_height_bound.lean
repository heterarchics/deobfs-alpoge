import Proofs.irreducibility_height_bounds
import Proofs.witt_vector_diophantine_bound
import Proofs.root_height_bounds_3
import Proofs.height_bound_polynomial

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def height_bound_formula_root_height_bound_homogenization (cm int_to_rat_coe : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + int_to_rat_coe a N d * (cm a N d + 1)

private theorem log_discr_lower_bound {F : Type} [Field F] [NumberField F]
    (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) :
    1 + Real.log |(discr F : ℝ)| ≤ height_bound_constant_root_height_bound_homogenization G α β lam := by
  unfold height_bound_constant_root_height_bound_homogenization
  linarith [valuation_nonneg_on_univariate G, normalized_log_height_nonneg_number_field_log_height_bounds α, normalized_log_height_nonneg_number_field_log_height_bounds β, valuation_nonneg_on_polynomials lam]

theorem main_height_bound_root_height_bound_homogenization :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ height_bound_constant_root_height_bound_homogenization G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ height_bound_constant_root_height_bound_homogenization G α β lam ∧
      (diophantine_approximation_height_bounds.ht t ≤ (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d *
        height_bound_constant_root_height_bound_homogenization G α β lam ∨
       ∃ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_2 : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F)
         (z : Fin 5 → 𝓞 F),
        monic_homogeneous_coeff_structure a N index_type_b_index_type_construction ∧
        matrix_step_function_data_structure a N (map_poly_to_base_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_2.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ (height_bound_formula_root_height_bound_homogenization
          (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d * height_bound_constant_root_height_bound_homogenization G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3
          degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d * height_bound_constant_root_height_bound_homogenization G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3
          degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d * height_bound_constant_root_height_bound_homogenization G α β lam ∧
        (∀ m, Real.log (max 1 (house ((h_aux_2.coeff m : 𝓞 F) : F))) ≤ (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3
          degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d * height_bound_constant_root_height_bound_homogenization G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3
          degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d * height_bound_constant_root_height_bound_homogenization G α β lam ∧
        (∀ i, (pair_of_polynomials index_type_b_index_type_construction m0 i).totalDegree ≤ total_degree_bound_root_height_bound_homogenization a N d ∧
          (∀ m, Real.log (max 1 (house (((pair_of_polynomials index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤
            (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d *
              height_bound_constant_root_height_bound_homogenization G α β lam) ∧
          MvPolynomial.eval z (pair_of_polynomials index_type_b_index_type_construction m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ weight_vector_root_height_bound_homogenization a l * (diophantine_approximation_height_bounds.ht t +
          (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d * height_bound_constant_root_height_bound_homogenization
            G α β lam)) ∧
        (d : ℝ) * (diophantine_approximation_height_bounds.ht t - (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3)
          cubic_bound_function) a N d * height_bound_constant_root_height_bound_homogenization G α β lam) ≤ negation_vector (Algebra.norm ℤ (z 0)) ∧
        negation_vector (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (diophantine_approximation_height_bounds.ht t + (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3
          degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function) a N d * height_bound_constant_root_height_bound_homogenization G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative
          (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := log_discr_lower_bound G α β lam
  have hL := log_abs_discr_nonneg_height_bound_existence F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have preservation : (0 : ℝ) ≤ composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 a N d := Nat.cast_nonneg _
  have cq_ne_zero : (0 : ℝ) ≤ cubic_bound_function a N d := Nat.cast_nonneg _
  have hc : (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function a N d : ℝ) =
      composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 a N d +
        cubic_bound_function a N d * (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 a N d + 1) := by
    push_cast [height_bound_formula_root_height_bound_homogenization]
    ring
  rw [hc]
  rcases schmidt_subspace_main_root_height_bound_homogenization a N d F hd G α β lam hD s t hst with h_j_bound_2 |
    ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_2, s', t', h_ring_2, h_nonvanishing, power_series_homogenized_eval, nonvanishing_persists, h_conjugation_transfer, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, height_zero_one_bound, h1t, bounded_integral_power_and_root, hlo, bound_monotone_exponent, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg cq_ne_zero h1) (by linarith : (0 : ℝ) ≤ height_bound_constant_root_height_bound_homogenization G α β lam)]
  right
  obtain ⟨m0, z, h_preservation, hm0, hz, h_log_ratio, h_upper_bound_4, h_last_4, norm_nonneg_z, hxz⟩ :=
    main_height_bound_theorem_root_height_bound_homogenization_3 a N d F hd index_type_b_index_type_construction s' t' _ (mul_nonneg preservation (by linarith)) hD.a1 hD.N2
      h_ring_2 power_series_homogenized_eval height_zero_one_bound h1t bounded_integral_power_and_root hw
  generalize height_bound_constant_root_height_bound_homogenization G α β lam = X at *
  generalize (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 a N d : ℝ) = cm at *
  generalize (cubic_bound_function a N d : ℝ) = int_to_rat_coe at *
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have minpoly_nat_degree_ne_zero : cm * X ≤ (cm + int_to_rat_coe * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg cq_ne_zero (by linarith : 0 ≤ cm + 1)) h_log_height_nonneg_3]
  have h_q_eval_y_in_k : int_to_rat_coe * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤ (cm + int_to_rat_coe * (cm + 1)) * X := by
    nlinarith [mul_nonneg cq_ne_zero (sub_nonneg.2 hX), mul_nonneg preservation h_log_height_nonneg_3]
  have hqm : int_to_rat_coe * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤ (cm + int_to_rat_coe * (cm + 1)) * X := by
    nlinarith [mul_nonneg cq_ne_zero (sub_nonneg.2 hX)]
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_2, m0, z, h_ring_2, h_nonvanishing, fun i m => (power_series_homogenized_eval i m).trans minpoly_nat_degree_ne_zero, nonvanishing_persists.trans minpoly_nat_degree_ne_zero,
    h_conjugation_transfer.trans minpoly_nat_degree_ne_zero, fun m => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat m).trans minpoly_nat_degree_ne_zero, hm0.trans h_q_eval_y_in_k,
    fun i => ⟨(h_preservation i).1, fun m => ((h_preservation i).2.1 m).trans h_q_eval_y_in_k, (h_preservation i).2.2⟩, fun l => ?_, ?_, ?_,
    h_last_4, norm_nonneg_z, height_zero_one_bound, hxz⟩
  · have hwt : 0 ≤ weight_vector_root_height_bound_homogenization a l := by fin_cases l <;> simp [weight_vector_root_height_bound_homogenization]
    exact (hz l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) moller_character_formula).trans h_log_ratio
  · exact h_upper_bound_4.trans (mul_le_mul_of_nonneg_left (by linarith) moller_character_formula)

def cubic_bound_constant_scaled (c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d + 1) * (4 * expanded_degree_bound a N + 4)

theorem combined_bound_dominates (c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ cubic_bound_constant_scaled c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    Q ≤ cubic_bound_constant_scaled c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ cubic_bound_constant_scaled c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ cubic_bound_constant_scaled c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d) * (c1 a N d + 1) ≤ cubic_bound_constant_scaled c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    2 * (2 * expanded_degree_bound a N + 1) * c1 a N d ≤ cubic_bound_constant_scaled c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) := by
  unfold cubic_bound_constant_scaled
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * expanded_degree_bound a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * expanded_degree_bound a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

private theorem degree_param_lower_bound {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * total_degree_bound_root_height_bound_homogenization a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * total_degree_bound_root_height_bound_homogenization a N d := by
  unfold total_degree_bound_root_height_bound_homogenization final_degree_threshold
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have defect_bound : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (expanded_degree_bound a N + 100 * a ^ 2 * N ^         4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (expanded_degree_bound a N + 100 * a ^ 2 *        N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (expanded_degree_bound a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (expanded_degree_bound a N + 100 * a ^ 2 * N ^ 4 +        5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem final_inequality_chain_root_height_bound_homogenization (c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((cubic_bound_constant_scaled c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (matrix_divisibility_implies_subspace_preservation a N d : ℝ) * (1 + c1 a N d * X) + shifted_cl_index a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d :
        ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * expanded_degree_bound a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / total_degree_bound_root_height_bound_homogenization a N d ≤
        (expanded_degree_bound a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ total_degree_bound_root_height_bound_homogenization a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h_det_norm_lower_bound hlo bound_monotone_exponent h_log_bound_2
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, bounded_isotropic_set_cardinality⟩ := combined_bound_dominates c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d J₀ Q
  obtain ⟨s1, s2⟩ := degree_param_lower_bound ha hN hd
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ cubic_bound_constant_scaled c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h_log_height_nonneg_3) h_det_norm_lower_bound
  have e1 := below _ ceiling_quotient_formula
  have e2 := below _ degree_formula_local_embedding_approximation
  have eval_rename_sum_inr_eq_aeval_map := below _ unit_shift_lemma
  have bounded_rational_projection_from_linear_map := below _ pair_four_eq_neg_2
  have bounded_height_and_index_main_implication := below _ pair_five_eq_inv
  have nonzero_weight_existence_main_implication_chains_2 := below _ bounded_isotropic_set_cardinality
  push_cast at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * total_degree_bound_root_height_bound_homogenization a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * total_degree_bound_root_height_bound_homogenization a N d := by
    exact_mod_cast s2
  have h_integrality_cast : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have h_ten_d_le : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have valuation_subalgebra_aeval : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have reindex_multiset_element : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have transition_matrix_existence : (0 : ℝ) < total_degree_bound_root_height_bound_homogenization a N d := by
    have : 0 < total_degree_bound_root_height_bound_homogenization a N d := by
      unfold total_degree_bound_root_height_bound_homogenization final_degree_threshold; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (total_degree_bound_root_height_bound_homogenization a N d : ℝ)
  set n : ℝ := (expanded_degree_bound a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := Nat.cast_nonneg _
  have cx_nonneg : 0 ≤ c * X := mul_nonneg hc0 h_log_height_nonneg_3
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have left_kernel_of_one_minus_eps : 0 < m * h := mul_pos (by linarith) height_bound_with_discriminant_height_and_lattice_definitions
  have h_house_bound_m : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) height_bound_with_discriminant_height_and_lattice_definitions.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨left_kernel_of_one_minus_eps, ?_, by linarith, by linarith, div_nonneg (by linarith) left_kernel_of_one_minus_eps.le,
    div_mul_cancel₀ _ left_kernel_of_one_minus_eps.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ left_kernel_of_one_minus_eps]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ left_kernel_of_one_minus_eps]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right h_integrality_cast height_bound_with_discriminant_height_and_lattice_definitions.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right h_ten_d_le height_bound_with_discriminant_height_and_lattice_definitions.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left nonzero_weight_existence_main_implication_chains_2.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have graded_eigenvector_fixed : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ transition_matrix_existence left_kernel_of_one_minus_eps]
      linarith [mul_le_mul_of_nonneg_right key transition_matrix_existence.le, mul_le_mul_of_nonneg_right r1 height_bound_with_discriminant_height_and_lattice_definitions.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((matrix_divisibility_implies_subspace_preservation a N d : ℝ) + shifted_cl_index a N d) * (1 + c * X) ≤
        ((matrix_divisibility_implies_subspace_preservation a N d : ℝ) + shifted_cl_index a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 height_bound_with_discriminant_height_and_lattice_definitions.le]

def compose_weighted_eval_height_function (int_to_rat_coe : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  cubic_bound_constant_scaled (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) int_to_rat_coe)
    (combined_counting_function (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) degree_bound_formula_root_height_bound_homogenization_2) (degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bound_homogenization_3)

theorem composed_function_satisfies_main_property : main_diophantine_approximation_property_root_height_bound_homogenization (compose_weighted_eval_height_function cubic_bound_function) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_det_norm_lower_bound
  obtain ⟨moller_column_decomposition, hX1, hXD, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := main_height_bound_root_height_bound_homogenization a N d F hd G α β lam hD s t hst
  have hc1 := (combined_bound_dominates (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3)
    cubic_bound_function) (combined_counting_function (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) degree_bound_formula_root_height_bound_homogenization_2)
    (degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bound_homogenization_3) a N d J₀ Q).2.2.2.1
  have hcR : (height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function a N d : ℝ) *
      height_bound_constant_root_height_bound_homogenization G α β lam < diophantine_approximation_height_bounds.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h_det_norm_lower_bound
  rcases aeval_homogeneous_scaling_span_integrality_transcendence with h_j_bound_2 | ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_2, m0, z, h_ring_2, h_nonvanishing, power_series_homogenized_eval, nonvanishing_persists, h_conjugation_transfer, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, preservation, h_preservation, hz,
    hlo, bound_monotone_exponent, hm0, norm_nonneg_z, height_zero_one_bound, hxz⟩
  · linarith
  obtain ⟨E₃, lie_adj_intertwining, obtain_e3_result, h_frobenius_result⟩ := irreducibility_criterion_extended a N d F hd index_type_b_index_type_construction α₁ β₁ h_aux_2 _
    (by positivity) h_ring_2 h_nonvanishing height_zero_one_bound power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  set c1 := height_bound_formula_root_height_bound_homogenization (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) cubic_bound_function
  have hΛ : 0 ≤ (c1 a N d : ℝ) * height_bound_constant_root_height_bound_homogenization G α β lam := by positivity
  have h_z_ne_zero : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      diophantine_approximation_height_bounds.ht t + c1 a N d * height_bound_constant_root_height_bound_homogenization G α β lam := by simpa [weight_vector_root_height_bound_homogenization] using hz 0
  have log_house_bound_6 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      diophantine_approximation_height_bounds.ht t + c1 a N d * height_bound_constant_root_height_bound_homogenization G α β lam := by simpa [weight_vector_root_height_bound_homogenization] using hz 2
  obtain ⟨E, h_e_eq_zero, h_e_exists, h_log_bound_2, h_trunc_error_bound⟩ := main_witt_vector_diophantine_result a N d F hd index_type_b_index_type_construction m0 z E₃ _ _ hΛ
    (by linarith) lie_adj_intertwining h_ring_2 power_series_homogenized_eval preservation h_z_ne_zero log_house_bound_6 hm0 norm_nonneg_z height_zero_one_bound hxz fun q => (h_preservation q).2.2
  obtain ⟨h_pos_2, j_squared_eq_neg_one, image_bound, one_minus_eps_commutes_with_ad, g_nonzero_tau, h_entropy_bound_7, h_eps_prop, comm_cond, rank_subset_le, h_mem_4, term_nwtnhz⟩ :=
    final_inequality_chain_root_height_bound_homogenization c1 (combined_counting_function (composite_degree_bound_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) degree_bound_formula_root_height_bound_homogenization_2)
      (degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bound_homogenization_3) a N d J₀ Q hD.a1 hD.N2 moller_column_decomposition _ _ _ (negation_vector E) hX1 h_det_norm_lower_bound hlo bound_monotone_exponent
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht t = J at *
  generalize (diophantine_approximation_height_bounds.ht t + c1 a N d * height_bound_constant_root_height_bound_homogenization G α β lam) / J = τ at *
  refine ⟨J, index_type_b_index_type_construction, m0, z, τ, E, j_squared_eq_neg_one, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans image_bound,
    g_nonzero_tau, fun l => ⟨?_, ?_⟩, fun i => ⟨(h_preservation i).1, fun m => ?_, (h_preservation i).2.2⟩, rank_subset_le, h_mem_4, h_e_eq_zero, term_nwtnhz,
    fun p _ σ h_mul_ne_zero hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(weight_vector_root_height_bound_homogenization a l)) * h_entropy_bound_7)
  · fin_cases l <;> simp [weight_vector_root_height_bound_homogenization] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((h_preservation i).2.1 m) (Nat.cast_nonneg Q)).trans one_minus_eps_commutes_with_ad
  · obtain ⟨h_first, h_sigma_prop, h_bound_18, hx', hm', h_alg_extension_eq⟩ := h_trunc_error_bound p σ h_mul_ne_zero
    exact ⟨_, _, _, h_first, h_frobenius_result p σ (fun h => h_mul_ne_zero (h.trans h_e_exists)) hkp, h_sigma_prop, h_bound_18, hx', hm', h_alg_extension_eq⟩

end multivariate_polynomial_homogeneous.heights_valuations_kahler

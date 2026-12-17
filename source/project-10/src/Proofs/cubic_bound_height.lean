import Proofs.homogeneous_poly_house_bounds
import Proofs.adelic_height_bound
import Proofs.minkowski_ideal_existence
import Proofs.height_log_norm_identity

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial Module bounded_height_framework.D.number_field_data_structure_number_field_p_adic_transfer_2

def cubic_bound_function (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

theorem cubic_bound_dominates_linear_terms (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ cubic_bound_function a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ cubic_bound_function a N d ∧
    (d : ℝ) + 2 ≤ cubic_bound_function a N d ∧ (N : ℝ) + 1 ≤ cubic_bound_function a N d ∧
    (2 : ℝ) ≤ cubic_bound_function a N d := by
  have hK : (cubic_bound_function a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    unfold cubic_bound_function; push_cast; ring
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S : ℝ := (a : ℝ) * N + d + 2 with hS
  have hS2 : 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                         linarith
  have hSd : (d : ℝ) + 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                                   linarith
  have h_witness_33 : (N : ℝ) + 1 ≤ S := by linarith
  have det_diophantine : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  rw [hK]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem monotone_linear_bound_root_height_bounds_3 {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (boolean_component_weight : v ≤ h + c * Y) : v ≤ 1 * (h + K * Y) := by
  have := mul_le_mul_of_nonneg_right hc hY
  linarith

theorem combined_linear_bound_root_height_bounds_3 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (lambda_le_y : Λ ≤ Y) (h_contradiction : N + a * N ≤ 2 * S)
    (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) : N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have log_height_nonneg_3 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  have hA : S ≤ a * Y * S := le_mul_of_one_le_left hS log_height_nonneg_3
  have hB : Y ≤ a * Y := le_mul_of_one_le_left (by linarith) ha
  have hC : a * Y * (2 * S + 3) ≤ a * Y * K := mul_le_mul_of_nonneg_left hK (by linarith)
  nlinarith

theorem cubic_bound_satisfies_requirements : bounded_height_solution_existence_root_height_bounds_3 cubic_bound_function := by
  intro a N d F _ _ hd index_type_b_index_type_construction s' t' Λ hΛ ha hN h_ring power_series_homogenized_eval height_zero_one_bound h1t existence_special_eigenvector height_of_pair_u_one
  subst hd
  have moller_column_decomposition : 1 ≤ finrank ℚ F := Module.finrank_pos
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_log_discr_bound : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have subfield_gen_canonical_le : bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system; linarith
  have lambda_le_y : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  generalize h_y_def_3 : 1 + Λ + Real.log |(discr F : ℝ)| = Y at subfield_gen_canonical_le h_log_discr_bound lambda_le_y ⊢
  have h_r_bound_le_qy : 1 ≤ Y := by rw [← h_y_def_3]; linarith
  have log_height_nonneg_3 : 0 ≤ Y := by linarith
  obtain ⟨cod_restrict_ring_hom, determinant_nat_abs, cubic_bound_component, pair_four_eq_neg, degree_formula_local_embedding_approximation⟩ := cubic_bound_dominates_linear_terms a N (finrank ℚ F) ha
  generalize h_k_def_2 : (cubic_bound_function a N (finrank ℚ F) : ℝ) = K at cod_restrict_ring_hom determinant_nat_abs cubic_bound_component pair_four_eq_neg degree_formula_local_embedding_approximation ⊢
  have h_canonical_choice : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation log_height_nonneg_3
  have hh : 0 ≤ diophantine_approximation_height_bounds.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_log_two_gt : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨z₀, x₀, hx0, hzx, rank_subset_le, h_l_zero, -, h_descent_approx, hm⟩ :=
    bounded_height_framework.F.main_adelic_theorem bounded_height_framework.F.minkowski_existence_holds bounded_height_framework.F.height_log_norm_identity_main bounded_height_framework.F.integral_element_height_axioms_hold F t' (Real.log 2)
      h_log_two_gt (fun w => by rw [Real.exp_log two_pos]; exact height_of_pair_u_one w)
  generalize h_height_def : diophantine_approximation_height_bounds.ht t' = h at hh rank_subset_le h_l_zero h_descent_approx ⊢
  have hxF : (x₀ : F) ≠ 0 := by exact_mod_cast hx0
  have hxh : house (x₀ : F) ≤ Real.exp (h + Y) :=
    (house_le_exp_log x₀).trans (Real.exp_le_exp.2 (by linarith))
  have h_house_bound_3 : house (z₀ : F) ≤ Real.exp (h + 2 * Y) :=
    (house_le_exp_log z₀).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z₀, x₀} with eq_i_def
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x₀ ∈ I := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at this
    exact hx0 this
  have from_membership : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
  set m₀ : 𝓞 F := (Ideal.absNorm I : 𝓞 F) with m_zero_def_2
  have h_cast_abs_norm : ((m₀ : 𝓞 F) : F) = (Ideal.absNorm I : F) := by simp [m_zero_def_2]
  have h_house_eq : house ((m₀ : 𝓞 F) : F) = Ideal.absNorm I := by
    rw [h_cast_abs_norm]
    have := house_intCast (K := F) (Ideal.absNorm I : ℤ)
    simpa using this
  have h_d_le_ypow : (finrank ℚ F : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ finrank ℚ F * Y := mul_le_mul_of_nonneg_left subfield_gen_canonical_le moller_character_formula
  have h_house_bound_m : house ((m₀ : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [h_house_eq]
    have hpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast from_membership
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (hm.trans h_d_le_ypow)
  have h_m0_ne_zero : m₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : 𝓞 F => (w : F)) h0
    simp only [h_cast_abs_norm, map_zero] at this
    have kernel_nonzero : (Ideal.absNorm I : F) ≠ 0 := by exact_mod_cast (show Ideal.absNorm I ≠ 0 by omega)
    exact kernel_nonzero (by simpa using this)
  have hN1 := bounded_height_framework.F.house_function_and_height_multiplicativity.abs_norm_ge_one x₀ hx0
  have exp_norm_lower_bound : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x₀ : ℤ) : ℝ)| := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h_descent_approx)
    have e : (finrank ℚ F : ℝ) * (h - Real.log 2) = finrank ℚ F * h - finrank ℚ F * Real.log 2 := by ring
    have := mul_le_mul_of_nonneg_left h_log_two_nonneg moller_character_formula
    linarith
  obtain ⟨u₁, sum_problem_instance_parameters, hrel, hu₂, hu₁⟩ := existence_bezout_with_house_bound x₀ z₀ m₀ hx0 hh h_log_discr_bound hxh h_house_bound_3 h_house_bound_m exp_norm_lower_bound
    (Ideal.absNorm_mem I)
  have hM : (1 : ℝ) ≤ Real.exp (h + 2 * Y) := Real.one_le_exp (by linarith)
  obtain ⟨y, primitive_recursive_primitive_recursive_approximation_3, hy0, hyh⟩ := existence_root_with_house_bound h_ring (by omega) power_series_homogenized_eval existence_special_eigenvector x₀ z₀ hzx hM
    (hxh.trans (Real.exp_le_exp.2 (by linarith))) h_house_bound_3
  have build_W_prime_M_F_from_E : a * N ≤ bound_upper_root_height_bounds_3 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ bound_intermediate a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (bound_intermediate a N)]
  have h_degree_eq_2 : bound_upper_root_height_bounds_3 a N ≤ bound_scaled_by_degree a N (finrank ℚ F) := by
    unfold bound_scaled_by_degree
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have two_le_degree_bound : 2 ≤ bound_scaled_by_degree a N (finrank ℚ F) := by
    have : 2 ≤ a * N := by nlinarith
    omega
  have ring_equiv_mul_div_identity : bounded_height_framework.negation_vector (Algebra.norm ℤ x₀) = bounded_height_framework.F.log_abs_norm_algebraic_height_and_house_bound x₀ := by
    unfold bounded_height_framework.negation_vector bounded_height_framework.F.log_abs_norm_algebraic_height_and_house_bound
    rw [max_eq_right hN1]
  have log_k_nonneg : Real.log 2 ≤ K * Y := by linarith
  refine ⟨m₀, ![x₀, y, z₀, u₁, sum_problem_instance_parameters], fun i => ?_, ?_, fun l => ?_, ?_, ?_, h_m0_ne_zero, hx0, ?_⟩
  · fin_cases i
    · refine ⟨(total_degree_bound_from ha h_ring).trans (build_W_prime_M_F_from_E.trans h_degree_eq_2), fun m => ?_, ?_⟩
      · have hc : ∀ i m, house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := by
          intro i m
          have h1 := power_series_homogenized_eval i m
          rw [Real.log_le_iff_le_exp (by positivity)] at h1
          exact (le_max_right _ _).trans h1
        have hb := house_bound_of_transformed_poly_coeff h_ring (Real.exp_pos Λ).le hc m
        have hb' : house (((extend_index_to_fin7 index_type_b_index_type_construction).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
          refine hb.trans ?_
          rw [Real.exp_add]
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
        refine (house_bound_lift_growth _ (by positivity) hb').trans ?_
        have h_card_bijection : (N : ℝ) ≤ N * Y := le_mul_of_one_le_right (by positivity) h_r_bound_le_qy
        have noetherian_factorization : ((N : ℝ) + 1) * Y ≤ K * Y := mul_le_mul_of_nonneg_right pair_four_eq_neg log_height_nonneg_3
        have e : ((N : ℝ) + 1) * Y = N * Y + Y := by ring
        linarith
      · show MvPolynomial.eval _ (extend_index_to_fin7 index_type_b_index_type_construction) = 0
        rw [eval_rename_eval2_commute]
        exact hy0
    · refine ⟨?_, fun m => ?_, ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · have h_one_mem : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
        have h_idempotent_eq : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
            𝓞 F)) : F) ≤ 1 := by
          intro i j
          classical
          rw [MvPolynomial.coeff_X_mul']
          split_ifs
          · rw [MvPolynomial.coeff_X']
            split_ifs
            · simpa using h_one_mem.le
            · simp [NumberField.house]
          · simp [NumberField.house]
        have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            house ((m₀ : 𝓞 F) : F) := by
          classical
          rw [MvPolynomial.coeff_C]
          split_ifs
          · exact le_rfl
          · simp [NumberField.house, house_nonneg]
        have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
            MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
          push_cast
          have eval_rename_sum_inr_eq_aeval_map : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have e0 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          have bounded_rational_projection_from_linear_map : 3 * Real.exp (finrank ℚ F * Y) ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) :=
            mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map (Real.exp_pos _).le
          calc _ ≤ house _ + house _ + house _ := by
                refine (house_sub_le_add_homogeneous_poly_house_bounds _ _).trans ?_
                gcongr
                exact house_sub_le_add_homogeneous_poly_house_bounds _ _
            _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, h_idempotent_eq 3 0, h_idempotent_eq 4 2]
            _ ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) := by linarith
            _ = Real.exp (finrank ℚ F * Y + 2) := by rw [← Real.exp_add, add_comm]
        show bounded_height_framework.height_bound_monomial_system.log_house _ ≤ _
        refine (house_bound_lift_growth _ (by positivity) hb).trans ?_
        have := mul_le_mul_of_nonneg_right cubic_bound_component log_height_nonneg_3
        have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
        linarith
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination -hrel
  · refine (house_bound_lift_growth _ (by positivity) h_house_bound_m).trans ?_
    have := mul_le_mul_of_nonneg_right cubic_bound_component log_height_nonneg_3
    have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
    linarith
  · fin_cases l
    · show bounded_height_framework.height_bound_monomial_system.log_house x₀ ≤ 1 * _
      linarith
    · show bounded_height_framework.height_bound_monomial_system.log_house y ≤ (a : ℝ) * _
      have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
        have eval_rename_sum_inr_eq_aeval_map : Real.exp (h + 2 * Y) ^ a = Real.exp (a * (h + 2 * Y)) := (Real.exp_nat_mul _ _).symm
        rw [eval_rename_sum_inr_eq_aeval_map]
        calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      refine (house_bound_lift_growth _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
      exact combined_linear_bound_root_height_bounds_3 ha' h_r_bound_le_qy lambda_le_y (S := (a : ℝ) * N + finrank ℚ F + 2) (by linarith) (by positivity) cod_restrict_ring_hom
    · show bounded_height_framework.height_bound_monomial_system.log_house z₀ ≤ 1 * _
      linarith
    · show bounded_height_framework.height_bound_monomial_system.log_house u₁ ≤ 1 * _
      exact monotone_linear_bound_root_height_bounds_3 log_height_nonneg_3 determinant_nat_abs (house_bound_lift_growth _ (by positivity) hu₁)
    · show bounded_height_framework.height_bound_monomial_system.log_house sum_problem_instance_parameters ≤ 1 * _
      exact monotone_linear_bound_root_height_bounds_3 log_height_nonneg_3 (by linarith) (house_bound_lift_growth _ (by positivity) hu₂)
  · show _ ≤ bounded_height_framework.negation_vector (Algebra.norm ℤ x₀)
    rw [ring_equiv_mul_div_identity]
    refine le_trans ?_ h_descent_approx
    exact mul_le_mul_of_nonneg_left (by linarith) moller_character_formula
  · show bounded_height_framework.negation_vector (Algebra.norm ℤ x₀) ≤ _
    rw [ring_equiv_mul_div_identity]
    refine (bounded_height_framework.F.house_function_and_height_multiplicativity.height_bounded_by_degree_and_log x₀ hx0).2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) moller_character_formula
  · have hΔ := derivative_eval_nonvanishing_scaling (helper_predicate_transfer h_ring) hxF h1t
    have hz : (x₀ : F) * t' = (z₀ : F) := by rw [hzx, mul_comm]
    rw [hz] at hΔ
    exact hΔ

end bounded_height_framework.D

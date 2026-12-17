import Proofs.house_bound_polynomial_2
import Proofs.ideal_norm_height_bounds
import Proofs.house_bound_infinite_places
import Proofs.valuation_height_bounds_2

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D

def cubic_bound_function (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

private theorem bound_function_lower_estimates (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ cubic_bound_function a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ cubic_bound_function a N d ∧
    (d : ℝ) + 2 ≤ cubic_bound_function a N d ∧ (N : ℝ) + 1 ≤ cubic_bound_function a N d ∧
    (2 : ℝ) ≤ cubic_bound_function a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have h_sum_in_span : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have h_contradiction : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (cubic_bound_function a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [cubic_bound_function]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at h_sum_in_span h_contradiction ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem monotone_coefficient_substitution {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (boolean_component_weight : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

private theorem height_inequality_combination {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (lambda_le_y : Λ ≤ Y)
    (h_contradiction : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have h_scaled_bound_8 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

private theorem quadratic_polynomial_degree_bound {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem coefficient_house_bound {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have h_idempotent_eq : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (house_sub_le_add_multivariate_polynomial_homogeneous _ _).trans ?_
  linarith [house_sub_le_add_multivariate_polynomial_homogeneous (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    h_idempotent_eq 3 0, h_idempotent_eq 4 2]

theorem main_height_bound_theorem_root_height_bound_homogenization_3 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      monic_homogeneous_coeff_structure a N index_type_b_index_type_construction →
      (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 →
      MvPolynomial.eval ![1, t'] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 →
      (map_poly_to_base_field index_type_b_index_type_construction).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (pair_of_polynomials index_type_b_index_type_construction m0 i).totalDegree ≤ total_degree_bound_root_height_bound_homogenization a N d ∧
          (∀ m, Real.log (max 1 (house (((pair_of_polynomials index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤
            cubic_bound_function a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (pair_of_polynomials index_type_b_index_type_construction m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          cubic_bound_function a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          weight_vector_root_height_bound_homogenization a l *
            (diophantine_approximation_height_bounds.ht t' + cubic_bound_function a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (diophantine_approximation_height_bounds.ht t' - cubic_bound_function a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          bounded_height_framework.negation_vector (Algebra.norm ℤ (z 0)) ∧
        bounded_height_framework.negation_vector (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (diophantine_approximation_height_bounds.ht t' + cubic_bound_function a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 := by
  intro a N d F _ _ hd index_type_b_index_type_construction s' t' Λ hΛ ha hN hG hc _ h₁ existence_special_eigenvector ht
  subst hd
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have subfield_gen_canonical_le : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have lambda_le_y : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_log_d_le_e : height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold height_bound_monomial_system.discr_log_bound_height_bound_monomial_system; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at subfield_gen_canonical_le lambda_le_y h_log_d_le_e ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨cod_restrict_ring_hom, determinant_nat_abs, cubic_bound_component, pair_four_eq_neg, degree_formula_local_embedding_approximation⟩ := bound_function_lower_estimates a N (finrank ℚ F) ha
  generalize (cubic_bound_function a N (finrank ℚ F) : ℝ) = K at cod_restrict_ring_hom determinant_nat_abs cubic_bound_component pair_four_eq_neg degree_formula_local_embedding_approximation ⊢
  have h_canonical_choice : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation (by linarith)
  have rank_plus_two_le : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right cubic_bound_component (by linarith)
  have hh : 0 ≤ diophantine_approximation_height_bounds.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, rank_subset_le, h_l_zero, -, h_descent_approx, hm⟩ :=
    weil_height_bounds_2.bounded_element_integral_approximation_weil_height_bounds t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize diophantine_approximation_height_bounds.ht t' = h at hh rank_subset_le h_l_zero h_descent_approx ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (house_le_exp_log_house x).trans (Real.exp_le_exp.2 (by linarith))
  have h_house_bound_2 : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (house_le_exp_log_house z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have h_house_bound_m : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left h_log_d_le_e moller_character_formula))
  have hN1 := power_basis_discriminant.algebraic_integer_norm_at_least_one hx
  have exp_norm_lower_bound : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h_descent_approx)
    nlinarith [mul_le_mul_of_nonneg_left h_log_two_nonneg moller_character_formula]
  obtain ⟨u₁, sum_problem_instance_parameters, hrel, hu₂, hu₁⟩ :=
    ideal_membership_house_bound x z _ hx hh subfield_gen_canonical_le hxh h_house_bound_2 h_house_bound_m exp_norm_lower_bound (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := bivariate_poly_root_house_bound hG (by omega) hc existence_special_eigenvector x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) h_house_bound_2
  have h_degree_eq : a * N ≤ total_degree_bound_root_height_bound_homogenization a N (finrank ℚ F) := by
    have : a * N ≤ final_degree_threshold a N := by
      unfold final_degree_threshold
      nlinarith [Nat.zero_le (expanded_degree_bound a N), Nat.le_mul_of_pos_right (a * N) (by positivity :
        0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have two_le_degree_bound : 2 ≤ total_degree_bound_root_height_bound_homogenization a N (finrank ℚ F) := le_trans (by nlinarith) h_degree_eq
  have ring_equiv_mul_div_identity : bounded_height_framework.negation_vector (Algebra.norm ℤ x) = weil_height_bounds_2.log_abs_norm_weil_height_bounds x := by
    rw [bounded_height_framework.negation_vector, weil_height_bounds_2.log_abs_norm_weil_height_bounds, max_eq_right hN1]
  have h_lambda_nonneg_2 : ∀ i m, house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, sum_problem_instance_parameters], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(total_degree_bound_of_condition ha hG).trans h_degree_eq,
        fun m => ?_, by simpa [pair_of_polynomials, eval_formula_root_height_bound_homogenization]⟩
      have hb : house (((eval_rename_substitute_root_height_bound_homogenization index_type_b_index_type_construction).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (transformed_poly_coeff_house_bound hG (Real.exp_pos Λ).le h_lambda_nonneg_2 m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (valuation_le_log_house _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right pair_four_eq_neg (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(quadratic_polynomial_degree_bound _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((pair_of_polynomials index_type_b_index_type_construction (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (coefficient_house_bound _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (valuation_le_log_house _ (by positivity) hb).trans ?_
        linarith
      · simp [pair_of_polynomials]
        linear_combination -hrel
  · refine (valuation_le_log_house _ (by positivity) h_house_bound_m).trans ?_
    linarith
  · fin_cases l
    · change height_bound_monomial_system.log_house x ≤ 1 * _
      linarith
    · change height_bound_monomial_system.log_house y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (valuation_le_log_house _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact height_inequality_combination ha' hY lambda_le_y (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) cod_restrict_ring_hom
    · change height_bound_monomial_system.log_house z ≤ 1 * _
      linarith
    · exact monotone_coefficient_substitution (by linarith) determinant_nat_abs (valuation_le_log_house _ (by positivity) hu₁)
    · exact monotone_coefficient_substitution (by linarith) (by linarith) (valuation_le_log_house _ (by positivity) hu₂)
  · change _ ≤ bounded_height_framework.negation_vector (Algebra.norm ℤ x)
    rw [ring_equiv_mul_div_identity]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) moller_character_formula) h_descent_approx
  · change bounded_height_framework.negation_vector (Algebra.norm ℤ x) ≤ _
    rw [ring_equiv_mul_div_identity]
    exact (weil_height_bounds_2.weil_height_bounds x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) moller_character_formula)
  · simpa [hzx, mul_comm] using derivative_nonvanishing_scaling (monic_condition_via_reduction hG) (by exact_mod_cast hx) h₁

end multivariate_polynomial_homogeneous.heights_valuations_kahler

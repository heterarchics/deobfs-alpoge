import Proofs.infinite_place_shift_bound

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section
variable {F : Type} [Field F] [NumberField F]

def shift_bound_param (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def degree_bound_param (a N d : ℕ) : ℕ := (a * N + 2) * (shift_bound_param a N d + d + 2)

def composite_bound_param_root_height_bounds_3 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + degree_bound_param a N d) + 1 + shift_bound_param a N d + degree_bound_param a N d

private theorem real_inequality_bound_root_height_bound_homogenization {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ shift_bound_param a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ degree_bound_param a N d * X := by
  have key : n + (1 + n + c) * d + n * shift_bound_param a N d ≤ degree_bound_param a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (shift_bound_param a N d) hn
    unfold degree_bound_param
    nlinarith
  have F_a_relation : (n : ℝ) + (1 + n + c) * d + n * shift_bound_param a N d ≤ degree_bound_param a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ shift_bound_param a N d := by exact_mod_cast hj
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right quadratic_form_real_part_nonnegativity hX
  have e2 : (n : ℝ) * j ≤ n * shift_bound_param a N d * X :=
    (mul_le_mul_of_nonneg_left hj' quadratic_form_real_part_nonnegativity).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * shift_bound_param a N d) * X := by nlinarith
    _ ≤ degree_bound_param a N d * X := mul_le_mul_of_nonneg_right F_a_relation (by linarith)

private theorem derivative_house_log_bound {a N : ℕ}
    {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_coeff_structure a N index_type_b_index_type_construction) {L : ℝ} (hL : 0 ≤ L)
    (bound_result_2 : ∀ i e, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative index_type_b_index_type_construction).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [derivative_coeff_formula_root_height_bound_homogenization, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine log_max_one_house_le_exp (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (index_type_b_index_type_construction.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((index_type_b_index_type_construction.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (log_max_one_le_exp_bound_multivariate_polynomial_homogeneous (bound_result_2 (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [house_nat_cast_eq]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (log_house_le_one ?_).trans_le (by positivity)
    simp [house_zero_eq_zero_multivariate_polynomial_homogeneous]

private theorem denominator_clearing_root_height_bound_homogenization (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F * (height_of_poly_over_poly G + height_of_mv_polynomial lam + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧ (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := simultaneous_integral_multiple_height_bound
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := simultaneous_integral_multiple_height_bound lam.support lam.coeff
  obtain ⟨m₃, h_common_multiple, common_multiple, hl2⟩ := simultaneous_integral_multiple_height_bound Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ h_common_multiple) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * height_of_poly_over_poly G := by
      rw [Finset.sum_sigma, height_of_poly_over_poly, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [height_of_mv_polynomial, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht (lam.coeff e) =
        finrank ℚ F * height_of_mv_polynomial lam := by
      rw [height_of_mv_polynomial, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht (![α, β] i) =
        finrank ℚ F * (diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ hl2]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (common_multiple 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (common_multiple 1 (Finset.mem_univ _))

end

theorem schmidt_subspace_main_root_height_bound_homogenization :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      diophantine_approximation_height_bounds.ht t ≤ (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) a N d * height_bound_constant_root_height_bound_homogenization G α β lam ∨
      ∃ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_2 : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        monic_homogeneous_coeff_structure a N index_type_b_index_type_construction ∧
        matrix_step_function_data_structure a N (map_poly_to_base_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_2.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤
          (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) a N d * height_bound_constant_root_height_bound_homogenization G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) a N d *
          height_bound_constant_root_height_bound_homogenization G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) a N d *
          height_bound_constant_root_height_bound_homogenization G α β lam ∧
        (∀ m, Real.log (max 1 (house ((h_aux_2.coeff m : 𝓞 F) : F))) ≤
          (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) a N d * height_bound_constant_root_height_bound_homogenization G α β lam) ∧
        MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 ∧
        MvPolynomial.eval ![1, t'] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 ∧
        (map_poly_to_base_field index_type_b_index_type_construction).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        diophantine_approximation_height_bounds.ht t ≤ diophantine_approximation_height_bounds.ht t' + (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) a N d * height_bound_constant_root_height_bound_homogenization G α β lam ∧
        diophantine_approximation_height_bounds.ht t' ≤ diophantine_approximation_height_bounds.ht t + (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3) a N d * height_bound_constant_root_height_bound_homogenization G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := height_bound_constant_root_height_bound_homogenization G α β lam with h_ratio_quantity_eq
  set J := shift_bound_param a N d with def_j_eq
  set K0 := degree_bound_param a N d with adjoin_def
  set cm := (composite_bound_param_root_height_bounds_3 degree_bound_formula_root_height_bound_homogenization_3 a N d : ℝ) with cm_def
  set cr := (degree_bound_formula_root_height_bound_homogenization_3 a N d : ℝ) with cr_def
  have hN := hD.N2
  have ha := hD.a1
  have hsum : height_of_poly_over_poly G + height_of_mv_polynomial lam + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β ≤ X := by
    simp only [h_ratio_quantity_eq, height_bound_constant_root_height_bound_homogenization]
    linarith [log_abs_discr_nonneg_height_bound_existence F]
  have hX1 : 1 ≤ X := by
    simp only [h_ratio_quantity_eq, height_bound_constant_root_height_bound_homogenization]
    linarith [valuation_nonneg_on_univariate G, valuation_nonneg_on_polynomials lam, normalized_log_height_nonneg_number_field_log_height_bounds α, normalized_log_height_nonneg_number_field_log_height_bounds β, log_abs_discr_nonneg_height_bound_existence F]
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have preservation : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [cm_def, cr_def, composite_bound_param_root_height_bounds_3, def_j_eq, adjoin_def]
    push_cast
    ring
  have h_cast_nonneg_2 : 0 ≤ cr := Nat.cast_nonneg _
  have h_nonneg_9 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have nonneg_product_bound : 0 ≤ cr * (1 + N + K0) := by positivity
  have k0_mul_bound : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h_log_height_nonneg_3
    linarith
  have h_j_times_bound : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h_log_height_nonneg_3
    linarith
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h_log_two_gt : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases height_of_finite_family_nonneg : t = 0
  · left
    rw [height_of_finite_family_nonneg, height_zero_height_bound_transcendence]
    exact mul_nonneg (by positivity) h_log_height_nonneg_3
  have h_is_homogeneous := resultant_is_homogeneous_root_height_bound_homogenization hD.form
  obtain ⟨j, h_degree_bound, q_pow_ne_zero, w_nonzero⟩ := unit_existence_for_update t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (project_x G (derivative G)))
    (homogeneous_nonzero_aeval_X_one_nonzero h_is_homogeneous (resultant_with_derivative_nonzero hD))
  have witness_exists : j ≤ J := h_degree_bound.trans (by
    rw [hd, def_j_eq, shift_bound_param]
    exact Nat.add_le_add_left (homogeneous_aeval_X_one_natDegree_le h_is_homogeneous) _)
  have h_eval_ne_zero_6 : MvPolynomial.eval ![-(j : F), 1] (project_x G (derivative G)) ≠ 0 := by
    rwa [aeval_X_one_eval_eq_mv_eval] at q_pow_ne_zero
  have h_j_lt_bound : (j : ℝ) ≤ J := by exact_mod_cast witness_exists
  have h_log_bound_8 : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul h_j_lt_bound (h_log_two_nonneg.trans hX1) h_log_two_gt j_squared_eq_neg_one
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := w_nonzero (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have j_plus_one_le_t : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ height_of_finite_family_nonneg]; ring
    rw [e]
    exact mul_ne_zero height_of_finite_family_nonneg hu0
  have h_frac_identity : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [h_frac_identity, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (w_nonzero w)
      _ = 2 := by norm_num
  have height_prop := (weil_height_bounds_2.height_basic_identities F (t⁻¹ + (j : F))).2.2.1
  have h_height_basic := (weil_height_bounds_2.height_basic_identities F t).2.2.1
  have height_log_bound : diophantine_approximation_height_bounds.ht (t / (1 + (j : F) * t)) ≤ diophantine_approximation_height_bounds.ht t + j * Real.log 2 := by
    rw [h_frac_identity, height_prop, ← h_height_basic]
    exact height_add_integer_bound t⁻¹ j
  have height_bound_step : diophantine_approximation_height_bounds.ht t ≤ diophantine_approximation_height_bounds.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h_frac_identity, height_prop, ← h_height_basic]
    simpa using height_sub_integer_bound (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, h_log_decomposition, h_integrable_on_2, coeff_in_ring, h_all_integral, product_in_ideal⟩ := denominator_clearing_root_height_bound_homogenization G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have h_nat_cast_mem (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace h_log_decomposition : Real.log m ≤ d * X :=
    hdR ▸ h_log_decomposition.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have h_j_bound_2 (x : F) (hx : diophantine_approximation_height_bounds.ht x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := integral_multiple_height_bound x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx moller_character_formula)
  have h_continuous_on_2 (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine h_j_bound_2 _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, height_zero_height_bound_transcendence]
      exact h_log_height_nonneg_3
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc diophantine_approximation_height_bounds.ht ((G.coeff i).coeff e) ≤ height_of_mv_polynomial (G.coeff i) :=
          Finset.single_le_sum (f := fun e => diophantine_approximation_height_bounds.ht ((G.coeff i).coeff e))
            (fun _ _ => normalized_log_height_nonneg_number_field_log_height_bounds _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ height_of_poly_over_poly G := Finset.single_le_sum (f := fun i => height_of_mv_polynomial (G.coeff i)) (fun _ _ => valuation_nonneg_on_polynomials _) hi
      _ ≤ X := by linarith [valuation_nonneg_on_polynomials lam, normalized_log_height_nonneg_number_field_log_height_bounds α, normalized_log_height_nonneg_number_field_log_height_bounds β]
  have h_log_bound_19 (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine h_j_bound_2 _ ?_
    by_cases he : e ∈ lam.support
    · calc diophantine_approximation_height_bounds.ht (lam.coeff e) ≤ height_of_mv_polynomial lam :=
            Finset.single_le_sum (f := fun e => diophantine_approximation_height_bounds.ht (lam.coeff e)) (fun _ _ => normalized_log_height_nonneg_number_field_log_height_bounds _) he
        _ ≤ X := by linarith [valuation_nonneg_on_univariate G, normalized_log_height_nonneg_number_field_log_height_bounds α, normalized_log_height_nonneg_number_field_log_height_bounds β]
    · rw [MvPolynomial.notMem_support_iff.1 he, height_zero_height_bound_transcendence]
      exact h_log_height_nonneg_3
  have h_continuous_at : Real.log (max 1 (house α)) ≤ d * X :=
    h_j_bound_2 α (by linarith [valuation_nonneg_on_univariate G, valuation_nonneg_on_polynomials lam, normalized_log_height_nonneg_number_field_log_height_bounds β])
  have h_beta_bound_2 : Real.log (max 1 (house β)) ≤ d * X :=
    h_j_bound_2 β (by linarith [valuation_nonneg_on_univariate G, valuation_nonneg_on_polynomials lam, normalized_log_height_nonneg_number_field_log_height_bounds α])
  have isderm_implies_homogeneity : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_m_le_exp_l : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 h_log_decomposition
  have all_evals_vanish_4 : monic_homogeneous_coeff_structure a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have wronskian_valuation_bounds_2 : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have h_log_height (i) : (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : analytic_growth_bounds F →+* analytic_growth_bounds F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := substituted_polynomial_in_integer_range (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (support_degree_constraint_root_height_bound_homogenization all_evals_vanish_4 he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (h_nat_cast_mem m) (e 0 + e 1 - 1)) (h_integrable_on_2 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [wronskian_valuation_bounds_2, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨index_type_b_index_type_construction, coeff_zero_ne⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_log_height i))
  have h_lift_to_field : map_poly_to_base_field index_type_b_index_type_construction = G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : analytic_growth_bounds F →+* analytic_growth_bounds F) := coeff_zero_ne
  obtain ⟨h_aux_2, h_log_pow_bound⟩ := RingHom.mem_range.1 (substituted_polynomial_in_integer_range lam m j 2 fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1
      (R.mul_mem (R.pow_mem (h_nat_cast_mem m) (e 0 + e 1 + 1)) (coeff_in_ring e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
    ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h_all_integral (R.mul_mem (h_nat_cast_mem j) product_in_ideal))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 product_in_ideal
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_beta1_eq : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have matrix_step_data : matrix_step_function_data_structure a N (map_poly_to_base_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_2.map (algebraMap (𝓞 F) F)) := by
    rw [h_lift_to_field, h_log_pow_bound, hα₁', h_beta1_eq]
    exact substitution_preserves hD isderm_implies_homogeneity (j : F)
  have h_ring_2 : monic_homogeneous_coeff_structure a N index_type_b_index_type_construction := condition_aN_reflects_injective RingOfIntegers.coe_injective
    ⟨matrix_step_data.form.monic, matrix_step_data.form.deg, matrix_step_data.form.hom⟩
  have delta_ne_zero_3 : project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction)) =
      linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) (project_x G (derivative G)) := by
    rw [h_lift_to_field]
    exact substitution_commutes_with_resultant hD.form.monic _ _
  have height_zero_one_bound :
      MvPolynomial.eval ![0, 1] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) ≠ 0 := by
    rw [delta_ne_zero_3, eval_of_substitution, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      homogeneous_eval_scaling_homogeneous_height_bounds h_is_homogeneous]
    exact mul_ne_zero (pow_ne_zero _ isderm_implies_homogeneity) h_eval_ne_zero_6
  set t' := t / (1 + (j : F) * t) with ht'
  have eval_substitution_eq : MvPolynomial.eval ![1, t'] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (project_x G (derivative G)) := by
    rw [delta_ne_zero_3, eval_of_substitution, ← homogeneous_eval_scaling_homogeneous_height_bounds h_is_homogeneous]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have existence_special_eigenvector : (map_poly_to_base_field index_type_b_index_type_construction).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_lift_to_field, eval_substitution_scaling hD.form (m : F) (j : F) s t j_plus_one_le_t, hst, mul_zero]
  have approx_comap_prop (i e) : Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((index_type_b_index_type_construction.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) : analytic_growth_bounds F →+* analytic_growth_bounds F)).coeff i).coeff e := by
      rw [← h_lift_to_field, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := homogeneous_substituted_coefficient_log_bound (hD.form.hom i hi.le) m j 0 hm1 (by positivity)
        (h_continuous_on_2 i) h_log_decomposition e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (real_inequality_bound_root_height_bound_homogenization hn (by omega) witness_exists hX1)
    · refine (log_house_le_one ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact house_zero_eq_zero_multivariate_polynomial_homogeneous.trans_le zero_le_one
      · rw [wronskian_valuation_bounds_2, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact house_one_eq_one_multivariate_polynomial_homogeneous.le
        · exact house_zero_eq_zero_multivariate_polynomial_homogeneous.trans_le zero_le_one
  have h_log_house_bound_9 (e) : Real.log (max 1 (house ((h_aux_2.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((h_aux_2.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) lam).coeff e := by
      rw [← h_log_pow_bound, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (homogeneous_substituted_coefficient_log_bound hD.is_homogeneous_2 m j 2 hm1 (by positivity) h_log_bound_19 h_log_decomposition
      e).trans (real_inequality_bound_root_height_bound_homogenization (by omega) (by omega) witness_exists hX1)
  have house_bound (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [house_nat_cast_eq]
          exact mul_le_mul h_m_le_exp_l (log_max_one_le_exp_bound_multivariate_polynomial_homogeneous hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have h_one_le_sz := real_inequality_bound_root_height_bound_homogenization (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) witness_exists hX1
  push_cast at h_one_le_sz
  have h_log_bound_6 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [house_nat_cast_eq, add_mul, one_mul]
            gcongr
            exacts [house_bound α h_continuous_at, house_bound β h_beta_bound_2]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (log_max_one_house_le_exp (by positivity) h).trans ?_
    linarith only [h_one_le_sz]
  have h_bounded_height_3 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [h_beta1_eq]
    refine (log_max_one_house_le_exp (by positivity) (house_bound β h_beta_bound_2)).trans ?_
    linarith only [h_one_le_sz, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (project_x G (derivative G)) = 0
  · left
    have hz' :
        MvPolynomial.eval ![1, t'] (project_x (map_poly_to_base_field index_type_b_index_type_construction) (derivative (map_poly_to_base_field index_type_b_index_type_construction))) = 0 := by
      rw [eval_substitution_eq, hz, mul_zero]
    have k0_nonneg : (0 : ℝ) ≤ K0 * X := by positivity
    have bounded_integral_power_and_root := height_bound_via_logarithmic_derivative hd h_ring_2 (L := N + K0 * X) (by positivity)
      (fun i e => (approx_comap_prop i e).trans (by linarith only [valuation_bound_submodule_2])) (derivative_house_log_bound h_ring_2
        k0_nonneg approx_comap_prop) height_zero_one_bound hz' hw'
    have cr_le_mul_x : cr ≤ cr * X := le_mul_of_one_le_right h_cast_nonneg_2 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [preservation]
      ring
    have h_crn_le : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [height_bound_step, bounded_integral_power_and_root, h_log_bound_8, cr_le_mul_x, h_log_two_nonneg, hX1, e1, e2, k0_nonneg, h_crn_le]
  · right
    refine ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_2, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', h_ring_2, matrix_step_data,
      fun i e => (approx_comap_prop i e).trans k0_mul_bound, h_log_bound_6.trans k0_mul_bound, h_bounded_height_3.trans k0_mul_bound,
      fun e => (h_log_house_bound_9 e).trans k0_mul_bound, height_zero_one_bound, ?_, existence_special_eigenvector, by linarith only [height_bound_step, h_log_bound_8, h_j_times_bound],
      by linarith only [height_log_bound, h_log_bound_8, h_j_times_bound], hw'⟩
    rw [eval_substitution_eq]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero isderm_implies_homogeneity j_plus_one_le_t)) hz

end multivariate_polynomial_homogeneous.heights_valuations_kahler

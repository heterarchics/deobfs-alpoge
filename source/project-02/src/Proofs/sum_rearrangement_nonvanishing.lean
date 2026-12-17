import Proofs.weighted_homogeneous_eval_2

noncomputable section
namespace bounded_height_framework.D
open Polynomial

theorem nat_mul_sub_mul_identity {a N : ℕ} (hN : 1 ≤ N) : a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

theorem expanded_sum_rearrangement {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤ arithmetic_expression_p_a_N p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (arithmetic_expression_p_a_N p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + arithmetic_expression_p_a_N p a N := by
  zify [hN, hD]
  simp only [arithmetic_expression_p_a_N]
  push_cast
  ring

theorem shifted_sum_rearrangement {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N) (hD : (a + 1) * p ≤ arithmetic_expression_p_a_N p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + arithmetic_expression_p_a_N p a N) :
    p * (a * (N - 1) * (N - 1)) + (arithmetic_expression_p_a_N p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + arithmetic_expression_p_a_N p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [arithmetic_expression_p_a_N]
  push_cast
  ring

theorem nonvanishing_under_lift_from_homogeneous_polynomials (h0 : valuation_axioms_root_height_bounds_3)
    (hres : ∀ {F : Type} [Field F] {a N w : ℕ} {G H : (analytic_growth_bounds F)[X]}, quotient_etale_pderiv_vanishing a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (residue_map_abbrev G H).IsHomogeneous (N * w)) : nonvanishing_under_lift := by
  intro p _ K _ _ _ a N index_type_a_index_type_construction C0 b hL _ hA q qs vanishing_of_t_entries R R' h_mem_5 local_smoothness_2 hq hqs hqt
  obtain ⟨α, β, lam, prod_ne_zero_3⟩ := hL.data
  have group_convolution_form := prod_ne_zero_3.form
  have h_hom_4 := hL.hom
  have hw1 := hL.period_matrix_col0
  obtain ⟨imaginary_part_inequality, hN2, hmonic, total_coeff_degree, hwG, -, -, h_coeff_condition, hwb, h_coeff_bound, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, bound_add_diophantine_approximation_bounds_7, hmono, hdt, homogeneous_poly_deriv_at_zero, gauss_valuation_on_polynomials, solution_bundle_eq, -⟩ := h0 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h_an_ge_one : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have le_mul_right_x : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have spectrum_map_composition_2 : (a + 1) * p ≤ arithmetic_expression_p_a_N p a N := by
    simp only [arithmetic_expression_p_a_N]
    nlinarith
  have h_main_result_8 : 2 * p ≤ arithmetic_expression_p_a_N p a N := by
    simp only [arithmetic_expression_p_a_N]
    nlinarith
  have h_delta_bound_8 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have zmod_two_2 := expanded_sum_rearrangement hN1 spectrum_map_composition_2
  have p_bound : 2 * p ≤ p * (a * N * (N - 1)) + arithmetic_expression_p_a_N p a N := by omega
  have ext_2 := shifted_sum_rearrangement hN1 h_an_ge_one spectrum_map_composition_2 p_bound
  have coord_projection_conv := nat_mul_sub_mul_identity (a := a) hN1
  simp only [combined_polynomial_root_height_bounds_3]
  unfold bounded_val_structure at local_smoothness_2
  generalize h_aeval_ne_zero_3 : index_type_a_index_type_construction.map (MvPolynomial.map (witt_vector_constant_coeff (p := p) (K := K))) = tower_fixed_subgroup at *
  generalize hG : map_aeval_to_polynomial tower_fixed_subgroup = G at *
  generalize hc : aeval_to_iterated_polynomial C0 = c at *
  generalize hΔ : aeval_to_polynomial (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup)) = Δ at *
  generalize hD : arithmetic_expression_p_a_N p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h_remainder_24 : a * (N - 1) * (N - 1) = matrix_dim at *
  generalize hk : ceiling_quotient_formula p N = k at *
  have an_le_pdelta : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h_delta_bound_8 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have weight_data_congr : ∀ {n m : ℤ} {u : K[X][X]}, n = m → nnreal_weighted_index a n u → nnreal_weighted_index a m u := fun h hu => h ▸ hu
  have coeff_weight_bound_valuation_weight_filtration : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → nnreal_weighted_index a n u → nnreal_weighted_index a m u := fun h hu => hmono _ _ _ h hu
  have h_weight_mul : ∀ {n m : ℕ} {u v : K[X][X]}, nnreal_weighted_index a n u → nnreal_weighted_index a m v → nnreal_weighted_index a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu frame_derivative_formula => weight_data_congr (by push_cast; ring) (hmul _ _ _ _ hu frame_derivative_formula)
  have h_weight_sub_2 : ∀ {n : ℕ} {u v : K[X][X]}, nnreal_weighted_index a n u → nnreal_weighted_index a n v → nnreal_weighted_index a n (u - v) :=
    fun hu frame_derivative_formula => (bound_add_diophantine_approximation_bounds_7 _ _ _ hu frame_derivative_formula).2
  have weight_data_base : nnreal_weighted_index a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h_weight_data_mul_2 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), nnreal_weighted_index a n u → nnreal_weighted_index a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using weight_data_base
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h_weight_mul ih hu
  have weight_data_result : nnreal_weighted_index a ((D - (a + 1) * p : ℕ) : ℤ) qs := weight_data_congr (by push_cast [Nat.cast_sub spectrum_map_composition_2]; ring) hqs
  have h_weight_vanishing : nnreal_weighted_index a ((D - 2 * p : ℕ) : ℤ) vanishing_of_t_entries := weight_data_congr (by push_cast [Nat.cast_sub h_main_result_8]; ring) hqt
  have h_b_le_n : nnreal_weighted_index a (matrix_dim : ℕ) b := weight_data_congr (by rw [← h_remainder_24]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have pow_le_house_pow : nnreal_weighted_index a ((p * (a * N) : ℕ) : ℤ) c := weight_data_congr (by push_cast; ring) hwc
  have g_le_n : nnreal_weighted_index a ((a * N : ℕ) : ℤ) G := weight_data_congr (by push_cast; ring) hwG
  have h_g_le_n : nnreal_weighted_index a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    weight_data_congr (by push_cast [Nat.cast_sub le_mul_right_x]; ring) (homogeneous_poly_deriv_at_zero _ _ g_le_n)
  have weight_data_deriv_sum : nnreal_weighted_index a ((a * N - 1 : ℕ) : ℤ) (coeff_derivative_sum G) :=
    weight_data_congr (by push_cast [Nat.cast_sub h_an_ge_one]; ring) (hdt _ _ g_le_n)
  have h_product_ne_zero : Δ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at h_coeff_condition
    omega
  have delta_le_n : nnreal_weighted_index a (δ : ℕ) (C Δ) := by
    have h' := (solution_bundle_eq ((0 : ℕ) : ℤ) Δ 1 h_product_ne_zero).2 weight_data_base
    rw [mul_one, h_coeff_condition] at h'
    exact weight_data_congr (by simp) h'
  have transition_matrix_existence : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have h_s_eq_2 : nnreal_weighted_index a ((p * δ + D : ℕ) : ℤ) R := by
    refine coeff_weight_bound_valuation_weight_filtration ?_ local_smoothness_2.1
    push_cast
    linarith
  have h_weight_data_3 : nnreal_weighted_index a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine coeff_weight_bound_valuation_weight_filtration ?_ local_smoothness_2.2
    push_cast [Nat.cast_sub p_bound]
    linarith
  obtain ⟨hb1, hb2_2⟩ := h_coeff_bound
  have weight_data_shift : nnreal_weighted_index a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : nnreal_weighted_index a (δ : ℕ) (C Δ - b * derivative G) := h_weight_sub_2 delta_le_n (weight_data_congr (by rw [coord_projection_conv]) (h_weight_mul h_b_le_n h_g_le_n))
    have h' := (gauss_valuation_on_polynomials N _ G _ hmonic total_coeff_degree hwG hnum).2
    rw [hb2_2, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact weight_data_congr (by push_cast [Nat.cast_sub h_delta_bound_8]; ring) h'
  obtain ⟨h1, norm_le_one_2⟩ := h_mem_5.1
  have weight_data_inst : nnreal_weighted_index a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : nnreal_weighted_index a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h_weight_mul (h_weight_data_mul_2 p delta_le_n) hq
    have t2 : nnreal_weighted_index a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      coeff_weight_bound_valuation_weight_filtration (by rw [← zmod_two_2]; push_cast; linarith) (h_weight_mul (h_weight_mul (h_weight_data_mul_2 p h_b_le_n) pow_le_house_pow) weight_data_result)
    have h' := (gauss_valuation_on_polynomials N _ G _ hmonic total_coeff_degree hwG (h_weight_sub_2 (h_weight_sub_2 t1 t2) h_s_eq_2)).2
    rw [norm_le_one_2, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact weight_data_congr (by push_cast [Nat.cast_sub (le_trans an_le_pdelta (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h_infimum⟩ := h_mem_5.2
  have distributivity_eq : nnreal_weighted_index a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : nnreal_weighted_index a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * vanishing_of_t_entries) := by
      rw [C_pow]
      exact weight_data_congr (by congr 1; omega) (h_weight_mul (h_weight_data_mul_2 p delta_le_n) h_weight_vanishing)
    have t2 : nnreal_weighted_index a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * coeff_derivative_sum G ^ p * qs) :=
      weight_data_congr (by rw [← ext_2]; push_cast; ring) (h_weight_mul (h_weight_mul (h_weight_data_mul_2 p h_b_le_n) (h_weight_data_mul_2 p weight_data_deriv_sum)) weight_data_result)
    have h' := (gauss_valuation_on_polynomials N _ G _ hmonic total_coeff_degree hwG (h_weight_sub_2 (h_weight_sub_2 t1 t2) h_weight_data_3)).2
    rw [h_infimum, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact weight_data_congr (by push_cast [Nat.cast_sub an_le_pdelta]; ring) h'
  have hp0 : 0 < p := hp1
  have hCF : weighted_degree_condition_root_height_bounds_3 a (a * N) tower_fixed_subgroup := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [group_convolution_form.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact group_convolution_form.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [group_convolution_form.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h_deriv_closed := hCF.bounded_complexity_derivative
  have triangular_matrix := hCF.monomial_weight
  have is_homogeneous : (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup)).IsHomogeneous δ := by
    have h' := hres group_convolution_form h_deriv_closed.1 h_deriv_closed.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [le_mul_right_x, hN1]; ring] at h'
  have deg_implies_homog := weighted_degree_implies_weighted_homogeneous hCF
  have implies_sum_bounds : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1 =
      ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (eval_substitute_x1 tower_fixed_subgroup) ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0 := by
    rw [hw1, commutes_with_map_root_height_bounds_3, h_aeval_ne_zero_3]
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup)) =
        ξ (0, 0) ^ (a * N) * eval_polynomial_at_pair G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 (eval_substitute_x1 tower_fixed_subgroup))) =
        ξ (0, 0) ^ (a * N - a) * eval_polynomial_at_pair (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 2 (eval_substitute_x1 tower_fixed_subgroup))) =
        ξ (0, 0) ^ (a * N - 1) * eval_polynomial_at_pair (coeff_derivative_sum G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * eval_polynomial_at_pair c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_of_weighted_homogeneous hCF ξ hx, hG]
    · rw [pderiv1_equals_derivative, eval_of_weighted_homogeneous h_deriv_closed ξ hx, derivative_commutes_with_dehom, hG]
    · rw [pderiv2_equals, eval_of_weighted_homogeneous triangular_matrix ξ hx, pderiv1_commutes_with_dehom, hG]
    · rw [eval_weighted_homogeneous_general h_hom_4 ξ hx, hc]
    · rw [eval_rename_homogeneous is_homogeneous ξ hx, hΔ]
  have q_exists : rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup))) -
      reindex_polynomial_root_height_bounds_3 a matrix_dim b * rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 (eval_substitute_x1 tower_fixed_subgroup)) = rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) * reindex_polynomial_root_height_bounds_3 a (δ - a * N) hb1 := by
    apply mv_polynomial_eq_of_eval_eq ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, eval_mv_poly_map, -, -, h_deficiency_eq⟩ := ev ξ hx
    have normalized_ratio_eq_p := congrArg (fun u => eval_polynomial_at_pair u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hb2_2
    simp only [subtractive_root_height_bounds_3, multiplicative_root_height_bounds_3, constant_root_height_bounds_3] at normalized_ratio_eq_p
    rw [map_sub, map_mul, map_mul, h_deficiency_eq, eval_mv_poly_map, e0, eval_transformed_polynomial_root_height_bounds_3 h_b_le_n ξ hx, eval_transformed_polynomial_root_height_bounds_3 weight_data_shift ξ hx]
    have ceiling_quotient_formula : ξ (0, 0) ^ matrix_dim * ξ (0, 0) ^ (a * N - a) = ξ (0, 0) ^ δ := by rw [← pow_add, coord_projection_conv]
    have degree_formula_local_embedding_approximation : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (δ - a * N) = ξ (0, 0) ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' h_delta_bound_8]
    linear_combination ξ (0, 0) ^ δ * normalized_ratio_eq_p -
      (eval_polynomial_at_pair b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        eval_polynomial_at_pair (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * ceiling_quotient_formula -
      (eval_polynomial_at_pair G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        eval_polynomial_at_pair hb1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * degree_formula_local_embedding_approximation
  have hB1 : rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup))) ^ p * reindex_polynomial_root_height_bounds_3 a D q -
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * reindex_polynomial_root_height_bounds_3 a matrix_dim b ^ p * reindex_polynomial_root_height_bounds_3 a (D - (a + 1) * p) qs * rename_to_fin3_fin2_root_height_bounds_3 K C0 -
      reindex_polynomial_root_height_bounds_3 a (p * δ + D) R = rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) * reindex_polynomial_root_height_bounds_3 a (p * δ + D - a * N) h1 := by
    apply mv_polynomial_eq_of_eval_eq ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, -, inverse_twelve_k_sq, h_deficiency_eq⟩ := ev ξ hx
    have normalized_ratio_eq_p := congrArg (fun u => eval_polynomial_at_pair u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) norm_le_one_2
    simp only [subtractive_root_height_bounds_3, multiplicative_root_height_bounds_3, power_root_height_bounds_3, constant_root_height_bounds_3, Polynomial.eval_pow] at normalized_ratio_eq_p
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h_deficiency_eq, e0, inverse_twelve_k_sq, eval_transformed_polynomial_root_height_bounds_3 hq ξ hx, eval_transformed_polynomial_root_height_bounds_3 h_b_le_n ξ hx, eval_transformed_polynomial_root_height_bounds_3 weight_data_result ξ hx, eval_transformed_polynomial_root_height_bounds_3 h_s_eq_2 ξ hx,
      eval_transformed_polynomial_root_height_bounds_3 weight_data_inst ξ hx]
    have ceiling_quotient_formula : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ D = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_mul, ← pow_add, mul_comm δ p]
    have degree_formula_local_embedding_approximation : ξ (0, 0) ^ p * (ξ (0, 0) ^ matrix_dim) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * ξ (0, 0) ^ (p * (a * N)) =
        ξ (0, 0) ^ (p * δ + D) := by
      rw [← zmod_two_2]
      ring
    have unit_shift_lemma : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - a * N) = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D) * normalized_ratio_eq_p +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * eval_polynomial_at_pair q (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * ceiling_quotient_formula -
      (eval_polynomial_at_pair b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        eval_polynomial_at_pair qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        eval_polynomial_at_pair c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * degree_formula_local_embedding_approximation -
      (eval_polynomial_at_pair G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        eval_polynomial_at_pair h1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * unit_shift_lemma
  have etale_lifting_3 : rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup))) ^ p * reindex_polynomial_root_height_bounds_3 a (D - 2 * p) vanishing_of_t_entries -
      reindex_polynomial_root_height_bounds_3 a matrix_dim b ^ p * reindex_polynomial_root_height_bounds_3 a (D - (a + 1) * p) qs * rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 2 (eval_substitute_x1 tower_fixed_subgroup)) ^ p -
      reindex_polynomial_root_height_bounds_3 a (p * δ + D - 2 * p) R' = rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) * reindex_polynomial_root_height_bounds_3 a (p * δ + D - 2 * p - a * N) h2 := by
    apply mv_polynomial_eq_of_eval_eq ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, int_mv_polynomial_eval, -, h_deficiency_eq⟩ := ev ξ hx
    have normalized_ratio_eq_p := congrArg (fun u => eval_polynomial_at_pair u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_infimum
    simp only [subtractive_root_height_bounds_3, multiplicative_root_height_bounds_3, power_root_height_bounds_3, constant_root_height_bounds_3, Polynomial.eval_pow] at normalized_ratio_eq_p
    simp only [map_sub, map_mul, map_pow]
    rw [h_deficiency_eq, e0, int_mv_polynomial_eval, eval_transformed_polynomial_root_height_bounds_3 h_weight_vanishing ξ hx, eval_transformed_polynomial_root_height_bounds_3 h_b_le_n ξ hx, eval_transformed_polynomial_root_height_bounds_3 weight_data_result ξ hx, eval_transformed_polynomial_root_height_bounds_3 h_weight_data_3 ξ hx,
      eval_transformed_polynomial_root_height_bounds_3 distributivity_eq ξ hx]
    have ceiling_quotient_formula : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ (D - 2 * p) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have degree_formula_local_embedding_approximation : (ξ (0, 0) ^ matrix_dim) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * (ξ (0, 0) ^ (a * N - 1)) ^ p =
        ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← ext_2]
      ring
    have unit_shift_lemma : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - 2 * p - a * N) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D - 2 * p) * normalized_ratio_eq_p +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * eval_polynomial_at_pair vanishing_of_t_entries (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * ceiling_quotient_formula -
      (eval_polynomial_at_pair b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        eval_polynomial_at_pair qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        eval_polynomial_at_pair (coeff_derivative_sum G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p) * degree_formula_local_embedding_approximation -
      (eval_polynomial_at_pair G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        eval_polynomial_at_pair h2 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * unit_shift_lemma
  have root_height_eq : rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup))) ^ p = reindex_polynomial_root_height_bounds_3 a matrix_dim b ^ p * rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 (eval_substitute_x1 tower_fixed_subgroup)) ^ p + rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) ^ p * reindex_polynomial_root_height_bounds_3 a (δ - a * N) hb1 ^ p := by
    rw [show rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup))) = reindex_polynomial_root_height_bounds_3 a matrix_dim b * rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 (eval_substitute_x1 tower_fixed_subgroup)) + rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) * reindex_polynomial_root_height_bounds_3 a (δ - a * N) hb1 by linear_combination q_exists, add_pow_char, mul_pow, mul_pow]
  have coeff_substitution : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1 - rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 (eval_substitute_x1 tower_fixed_subgroup)) ^ p * cross_monomial_pa p a - rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 2 (eval_substitute_x1 tower_fixed_subgroup)) ^ p * analytic_diophantine_approximation p - MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * rename_to_fin3_fin2_root_height_bounds_3 K C0 =
      ((a * N : ℕ) : complex_p_adic_instances K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) ^ p := by
    rw [implies_sum_bounds]
    exact frobenius_like_identity_weighted_homogeneous_root_height_bounds_3 C0 deg_implies_homog
  have key : rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] (residue_map_abbrev tower_fixed_subgroup (derivative tower_fixed_subgroup))) ^ p * (reindex_polynomial_root_height_bounds_3 a D q + reindex_polynomial_root_height_bounds_3 a (D - (a + 1) * p) qs * cross_monomial_pa p a + reindex_polynomial_root_height_bounds_3 a (D - 2 * p) vanishing_of_t_entries * analytic_diophantine_approximation p) =
      reindex_polynomial_root_height_bounds_3 a (p * δ + D) R + reindex_polynomial_root_height_bounds_3 a (p * δ + D - 2 * p) R' * analytic_diophantine_approximation p + rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) * (reindex_polynomial_root_height_bounds_3 a (p * δ + D - a * N) h1 + reindex_polynomial_root_height_bounds_3 a (p * δ + D - 2 * p - a * N) h2 * analytic_diophantine_approximation p) +
      rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) ^ p * (reindex_polynomial_root_height_bounds_3 a (δ - a * N) hb1 ^ p * reindex_polynomial_root_height_bounds_3 a (D - (a + 1) * p) qs * cross_monomial_pa p a - ((a * N : ℕ) : complex_p_adic_instances K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * reindex_polynomial_root_height_bounds_3 a matrix_dim b ^ p * reindex_polynomial_root_height_bounds_3 a (D - (a + 1) * p) qs) +
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1 * (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * reindex_polynomial_root_height_bounds_3 a matrix_dim b ^ p * reindex_polynomial_root_height_bounds_3 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + analytic_diophantine_approximation p * etale_lifting_3 + (reindex_polynomial_root_height_bounds_3 a (D - (a + 1) * p) qs * cross_monomial_pa p a) * root_height_eq - (reindex_polynomial_root_height_bounds_3 a matrix_dim b ^ p * reindex_polynomial_root_height_bounds_3 a (D - (a + 1) * p) qs) * coeff_substitution
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : complex_p_adic_instances K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) m →
        φ.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : complex_p_adic_instances K) ^ n).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (n * extended_weight_root_height_bounds_3 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (extended_weight_root_height_bounds_3 a p) v).pow n
    have degree_upper_bound : (MvPolynomial.C (a : K) : complex_p_adic_instances K) = (a : complex_p_adic_instances K) := map_natCast _ _
    have hS1 : (cross_monomial_pa p a : complex_p_adic_instances K).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p + p * a) := by
      rw [cross_monomial_pa, ← degree_upper_bound, ← pow_one (MvPolynomial.X ((1 : Fin 3), (1 : Fin 2)) : complex_p_adic_instances K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : complex_p_adic_instances K)]
      exact (wt (by simp [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3]) ((hX (0, 0) p).mul (hX (1, 1) 1))).sub
        (wt (by simp [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3] <;> ring) (((MvPolynomial.isWeightedHomogeneous_C (extended_weight_root_height_bounds_3 a p) (a : K)).mul
          (hX (1, 0) p)).mul (hX (0, 1) 1)))
    have analytic_approx : (analytic_diophantine_approximation p : complex_p_adic_instances K).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (2 * p) := by
      rw [analytic_diophantine_approximation, ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : complex_p_adic_instances K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : complex_p_adic_instances K)]
      exact (wt (by simp [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3] <;> ring) ((hX (0, 0) p).mul (hX (2, 1) 1))).sub
        (wt (by simp [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3] <;> ring) ((hX (2, 0) p).mul (hX (0, 1) 1)))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((transformed_polynomial_weighted_homogeneous_root_height_bounds_3 p weight_data_result).mul hS1)
    have eval_one_neg_three_sum_twelve := wt (n := D) (by omega) ((transformed_polynomial_weighted_homogeneous_root_height_bounds_3 p h_weight_vanishing).mul analytic_approx)
    exact ((transformed_polynomial_weighted_homogeneous_root_height_bounds_3 p hq).add e2).add eval_one_neg_three_sum_twelve
  ·
    obtain ⟨A1, hA1⟩ := divisibility_by_X0_power local_smoothness_2.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := divisibility_by_X0_power local_smoothness_2.2 (D + k) (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub p_bound]; linarith)
    rw [key, hA1, hA2]
    have m0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1} := Ideal.subset_span (Set.mem_insert _ _)
    have h_in_ideal_span : rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h_coeff_in_span_2 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1 ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 tower_fixed_subgroup), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 index_type_a_index_type_construction)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_in_ideal_span))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_in_ideal_span p hp0))) (Ideal.mul_mem_right _ _ h_coeff_in_span_2)
  ·
    intro ξ h_intro_witness h_intro_81 hx _ h_matrix_eq hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, h_intro_witness, h_intro_81, mul_zero, zero_mul, add_zero,
      zero_pow hp0.ne'] at hk'
    rw [eval_transformed_polynomial_root_height_bounds_3 h_s_eq_2 ξ hx, eval_transformed_polynomial_root_height_bounds_3 h_weight_data_3 ξ hx] at hk'
    apply h_matrix_eq
    have h_log_height_nonneg_4 : ξ (0, 0) ^ (p * δ + D - 2 * p) ≠ 0 := pow_ne_zero _ hx
    have hX2 : ξ (0, 0) ^ (2 * p) ≠ 0 := pow_ne_zero _ hx
    have pair_four_eq_neg_2 : ξ (0, 0) ^ (p * δ + D) = ξ (0, 0) ^ (p * δ + D - 2 * p) * ξ (0, 0) ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [pair_four_eq_neg_2] at hk'
    have h5 : ξ (0, 0) ^ (p * δ + D - 2 * p) * (ξ (0, 0) ^ (2 * p) * eval_polynomial_at_pair R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        eval_polynomial_at_pair R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * MvPolynomial.eval ξ (analytic_diophantine_approximation p)) = 0 := by
      linear_combination -hk'
    have reduction_coordinate_height_dichotomy := (mul_eq_zero.mp h5).resolve_left h_log_height_nonneg_4
    field_simp
    linear_combination reduction_coordinate_height_dichotomy

end bounded_height_framework.D

import Proofs.weighted_homogeneous_homogenization
import Proofs.poly_valuation_division
import Proofs.valuation_derivative_bounds

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem nat_arith_identity_sq {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

private theorem nat_arith_identity_with_p {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤
    degree_param_root_height_bound_homogenization p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (degree_param_root_height_bound_homogenization p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + degree_param_root_height_bound_homogenization p a N := by
  zify [hN, hD]
  simp only [degree_param_root_height_bound_homogenization]
  push_cast
  ring

private theorem nat_arith_identity_with_p_v2 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ degree_param_root_height_bound_homogenization p a N) (h2 : 2 * p ≤ p * (a * N * (N - 1)) +
        degree_param_root_height_bound_homogenization p a N) :
    p * (a * (N - 1) * (N - 1)) + (degree_param_root_height_bound_homogenization p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + degree_param_root_height_bound_homogenization p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [degree_param_root_height_bound_homogenization]
  push_cast
  ring

theorem main_result_30 : heights_valuations_kahler.main_conjecture_statement_root_height_bound_homogenization := by
  intro p _ K _ _ _ a N index_type_a_index_type_construction C0 b hL _ hA q qs vanishing_of_t_entries R R' h_mem_3 local_smoothness hq hqs hqt
  obtain ⟨α, β, lam, prod_ne_zero_x⟩ := hL.h_frobenius_lift
  have group_convolution_form := prod_ne_zero_x.monic_homog_deg_cond
  obtain ⟨imaginary_part_inequality, hN2, hmonic, total_coeff_degree, hwG, -, -, h_coeff_condition, hwb, h_coeff_bound, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, bound_add_diophantine_approximation_bounds_7, hmono, hdt, homogeneous_poly_deriv_at_zero, log_height_division_bound, solution_bundle_eq, -⟩ := heights_valuations_kahler.valuation_axioms_established K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h_an_ge_one : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have le_mul_right_x : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have spectrum_map_composition_2 : (a + 1) * p ≤ degree_param_root_height_bound_homogenization p a N :=
      by simp only [degree_param_root_height_bound_homogenization]; nlinarith
  have h_main_result : 2 * p ≤ degree_param_root_height_bound_homogenization p a N := by simp only [degree_param_root_height_bound_homogenization]; nlinarith
  have h_delta_bound_5 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have zmod_two_2 := nat_arith_identity_with_p hN1 spectrum_map_composition_2
  have p_bound : 2 * p ≤ p * (a * N * (N - 1)) + degree_param_root_height_bound_homogenization p a N := by omega
  have ext_2 := nat_arith_identity_with_p_v2 hN1 h_an_ge_one spectrum_map_composition_2 p_bound
  have coord_projection_conv := nat_arith_identity_sq (a := a) hN1
  simp only [weighted_sum_polynomial_root_height_bound_homogenization]
  unfold degree_bound_pair at local_smoothness
  generalize h_aeval_ne_zero : index_type_a_index_type_construction.map (MvPolynomial.map (witt_constant_coeff_ring_hom (p := p) (K := K))) = tower_fixed_subgroup at *
  generalize hG : heights_valuations_kahler.alg_hom_option_elim tower_fixed_subgroup = G at *
  generalize hc : aeval_C0_to_bivariate C0 = c at *
  generalize hΔ : aeval_delta_to_polynomial (project_x tower_fixed_subgroup (derivative tower_fixed_subgroup)) = Δ at *
  generalize hD : degree_param_root_height_bound_homogenization p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h_remainder_6 : a * (N - 1) * (N - 1) = matrix_dim at *
  generalize hk : ceil_ratio_p_over_4N p N = k at *
  have an_le_pdelta : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h_delta_bound_5 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have weight_data_congr : ∀ {n m : ℤ} {u : K[X][X]}, n = m → weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a m u :=
      fun h hu => h ▸ hu
  have coeff_weight_bound_valuation_weight_filtration : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a m u :=
    fun h hu => hmono _ _ _ h hu
  have h_weight_mul : ∀ {n m : ℕ} {u v : K[X][X]}, weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a m v →
      weighted_degree_bound_root_height_bound_homogenization_3 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu boolean_component_weight => weight_data_congr (by push_cast; ring) (hmul _ _ _ _ hu boolean_component_weight)
  have h_weight_sub_2 : ∀ {n : ℕ} {u v : K[X][X]}, weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a n v → weighted_degree_bound_root_height_bound_homogenization_3 a n (u - v) :=
    fun hu boolean_component_weight => (bound_add_diophantine_approximation_bounds_7 _ _ _ hu boolean_component_weight).2
  have weight_data_base : weighted_degree_bound_root_height_bound_homogenization_3 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h_weight_data_mul : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), weighted_degree_bound_root_height_bound_homogenization_3 a n u → weighted_degree_bound_root_height_bound_homogenization_3 a ((m * n : ℕ) : ℤ) (u ^
      m) := by
    intro n u m hu
    induction m with
    | zero => simpa using weight_data_base
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h_weight_mul ih hu
  have weight_data_result : weighted_degree_bound_root_height_bound_homogenization_3 a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    weight_data_congr (by push_cast [Nat.cast_sub spectrum_map_composition_2]; ring) hqs
  have h_weight_vanishing : weighted_degree_bound_root_height_bound_homogenization_3 a ((D - 2 * p : ℕ) : ℤ) vanishing_of_t_entries := weight_data_congr
      (by push_cast [Nat.cast_sub h_main_result]; ring) hqt
  have h_b_le_n : weighted_degree_bound_root_height_bound_homogenization_3 a (matrix_dim : ℕ) b := weight_data_congr (by rw [← h_remainder_6]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have pow_le_house_pow : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * (a * N) : ℕ) : ℤ) c := weight_data_congr (by push_cast; ring) hwc
  have g_le_n : weighted_degree_bound_root_height_bound_homogenization_3 a ((a * N : ℕ) : ℤ) G := weight_data_congr (by push_cast; ring) hwG
  have h_g_le_n : weighted_degree_bound_root_height_bound_homogenization_3 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    weight_data_congr (by push_cast [Nat.cast_sub le_mul_right_x]; ring) (homogeneous_poly_deriv_at_zero _ _ g_le_n)
  have weight_data_deriv_sum : weighted_degree_bound_root_height_bound_homogenization_3 a ((a * N - 1 : ℕ) : ℤ) (formal_derivative_x G) :=
    weight_data_congr (by push_cast [Nat.cast_sub h_an_ge_one]; ring) (hdt _ _ g_le_n)
  have h_product_ne_zero : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at h_coeff_condition
    omega
  have delta_le_n : weighted_degree_bound_root_height_bound_homogenization_3 a (δ : ℕ) (C Δ) := by
    have h' := (solution_bundle_eq ((0 : ℕ) : ℤ) Δ 1 h_product_ne_zero).2 weight_data_base
    rw [mul_one, h_coeff_condition] at h'
    exact weight_data_congr (by simp) h'
  have h_s_eq : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * δ + D : ℕ) : ℤ) R := by
    refine coeff_weight_bound_valuation_weight_filtration ?_ local_smoothness.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have h_weight_data_3 : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine coeff_weight_bound_valuation_weight_filtration ?_ local_smoothness.2
    push_cast [Nat.cast_sub p_bound]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, hb2_2⟩ := h_coeff_bound
  have weight_data_shift : weighted_degree_bound_root_height_bound_homogenization_3 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : weighted_degree_bound_root_height_bound_homogenization_3 a (δ : ℕ) (C Δ - b * derivative G) :=
      h_weight_sub_2 delta_le_n (weight_data_congr (by rw [coord_projection_conv]) (h_weight_mul h_b_le_n h_g_le_n))
    have h' := (log_height_division_bound N _ G _ hmonic total_coeff_degree hwG hnum).2
    rw [hb2_2, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact weight_data_congr (by push_cast [Nat.cast_sub h_delta_bound_5]; ring) h'
  obtain ⟨h1, norm_le_one_2⟩ := h_mem_3.1
  have weight_data_inst : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h_weight_mul (h_weight_data_mul p delta_le_n) hq
    have t2 : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      coeff_weight_bound_valuation_weight_filtration (by rw [← zmod_two_2]; push_cast; linarith) (h_weight_mul (h_weight_mul (h_weight_data_mul p h_b_le_n) pow_le_house_pow) weight_data_result)
    have h' := (log_height_division_bound N _ G _ hmonic total_coeff_degree hwG (h_weight_sub_2 (h_weight_sub_2 t1 t2) h_s_eq)).2
    rw [norm_le_one_2, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact weight_data_congr (by push_cast [Nat.cast_sub (le_trans an_le_pdelta (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h_infimum⟩ := h_mem_3.2
  have distributivity_eq : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * vanishing_of_t_entries) := by
      rw [C_pow]
      exact weight_data_congr (by congr 1; omega) (h_weight_mul (h_weight_data_mul p delta_le_n) h_weight_vanishing)
    have t2 : weighted_degree_bound_root_height_bound_homogenization_3 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * formal_derivative_x G ^ p * qs) :=
      weight_data_congr (by rw [← ext_2]; push_cast; ring) (h_weight_mul (h_weight_mul (h_weight_data_mul p h_b_le_n) (h_weight_data_mul p weight_data_deriv_sum)) weight_data_result)
    have h' := (log_height_division_bound N _ G _ hmonic total_coeff_degree hwG (h_weight_sub_2 (h_weight_sub_2 t1 t2) h_weight_data_3)).2
    rw [h_infimum, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact weight_data_congr (by push_cast [Nat.cast_sub an_le_pdelta]; ring) h'
  have hCF : weighted_degree_condition_root_height_bounds_3 a (a * N) tower_fixed_subgroup := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [group_convolution_form.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact group_convolution_form.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [group_convolution_form.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h_deriv_closed := hCF.derivative_preserves
  have is_homogeneous : (project_x tower_fixed_subgroup (derivative tower_fixed_subgroup)).IsHomogeneous δ := by
    have h' := resultant_homogeneous group_convolution_form h_deriv_closed.1 h_deriv_closed.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [le_mul_right_x, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (lift_to_power_ring K (eval_G_at_X1 tower_fixed_subgroup)) =
        ξ (0, 0) ^ (a * N) * eval_pair_root_height_bound_homogenization G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (lift_to_power_ring K (MvPolynomial.pderiv 1 (eval_G_at_X1 tower_fixed_subgroup))) =
        ξ (0, 0) ^ (a * N - a) *
          eval_pair_root_height_bound_homogenization (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (lift_to_power_ring K (MvPolynomial.pderiv 2 (eval_G_at_X1 tower_fixed_subgroup))) =
        ξ (0, 0) ^ (a * N - 1) * eval_pair_root_height_bound_homogenization (formal_derivative_x G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)
            ∧
      MvPolynomial.eval ξ (lift_to_power_ring K C0) =
        ξ (0, 0) ^ (p * (a * N)) * eval_pair_root_height_bound_homogenization c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (lift_to_power_ring K (MvPolynomial.rename ![(0 : Fin 3), 2] (project_x tower_fixed_subgroup (derivative
          tower_fixed_subgroup)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_homogenized_polynomial_root_height_bound_homogenization hCF ξ hx, hG]
    · rw [pderiv1_commutes_with_homogenization, eval_homogenized_polynomial_root_height_bound_homogenization h_deriv_closed ξ hx, map_commutes_with_derivative_root_height_bound_homogenization, hG]
    · rw [pderiv2_commutes_with_homogenization, eval_homogenized_polynomial_root_height_bound_homogenization hCF.shift_preserves_root_height_bound_homogenization ξ hx, map_commutes_with_homogenization, hG]
    · rw [weighted_homogeneous_eval_decomposition hL.mem_implies_is_weighted_homogeneous ξ hx, hc]
    · rw [homogeneous_rename_eval_decomposition is_homogeneous ξ hx, hΔ]
  have implies_sum_bounds := hL.eval_witt_gen
  rw [homogenization_commutes_with_ring_map, h_aeval_ne_zero] at implies_sum_bounds
  have coeff_substitution := cartier_operator_identity C0 (implies_weighted_homogeneous hCF)
  rw [← implies_sum_bounds] at coeff_substitution
  set ideal_theory_coefficients := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bound_homogenization p K)
      (eval_G_at_X1 index_type_a_index_type_construction)).coeff 1
  set pderiv_det := lift_to_power_ring K (MvPolynomial.rename ![(0 : Fin 3), 2] (project_x tower_fixed_subgroup (derivative tower_fixed_subgroup)))
  set eisenstein_series_bounds_2 := lift_to_power_ring K (eval_G_at_X1 tower_fixed_subgroup)
  set integer_vector_equiv := lift_to_power_ring K (MvPolynomial.pderiv 1 (eval_G_at_X1 tower_fixed_subgroup))
  set wronskian_vanishing_order := lift_to_power_ring K (MvPolynomial.pderiv 2 (eval_G_at_X1 tower_fixed_subgroup))
  set x0 : mv_poly_fin3_fin2_root_height_bound_homogenization K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have q_exists : pderiv_det - expand_u_to_mvpoly a matrix_dim b * integer_vector_equiv = eisenstein_series_bounds_2 * expand_u_to_mvpoly a (δ - a * N) hb1 := by
    refine mv_polynomial_eq_of_eval_eq_on_nonzero_coord ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, eval_mv_poly_map, -, -, h_deficiency_eq⟩ := ev ξ hx
    have normalized_ratio_eq_p := congrArg (fun u => eval_pair_root_height_bound_homogenization u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hb2_2
    simp only [sub_root_height_bound_homogenization, mul_root_height_bound_homogenization, mv_poly_eval_sum_const] at normalized_ratio_eq_p
    rw [map_sub, map_mul, map_mul, h_deficiency_eq, eval_mv_poly_map, e0, eval_transformed_polynomial_formula_root_height_bound_homogenization h_b_le_n ξ hx, eval_transformed_polynomial_formula_root_height_bound_homogenization weight_data_shift ξ hx]
    set x := ξ (0, 0)
    have ceiling_quotient_formula : x ^ matrix_dim * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, coord_projection_conv]
    have degree_formula_local_embedding_approximation : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by rw [← pow_add, Nat.add_sub_cancel' h_delta_bound_5]
    linear_combination x ^ δ * normalized_ratio_eq_p - (eval_pair_root_height_bound_homogenization b _ _ * eval_pair_root_height_bound_homogenization (derivative G) _ _) * ceiling_quotient_formula -
      (eval_pair_root_height_bound_homogenization G _ _ * eval_pair_root_height_bound_homogenization hb1 _ _) * degree_formula_local_embedding_approximation
  have hB1 : pderiv_det ^ p * expand_u_to_mvpoly a D q - x0 ^ p * expand_u_to_mvpoly a matrix_dim b ^ p * expand_u_to_mvpoly a (D - (a
      + 1) * p) qs *
      lift_to_power_ring K C0 - expand_u_to_mvpoly a (p * δ + D) R = eisenstein_series_bounds_2 * expand_u_to_mvpoly a (p * δ + D - a * N) h1 :=
          by
    refine mv_polynomial_eq_of_eval_eq_on_nonzero_coord ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, inverse_twelve_k_sq, h_deficiency_eq⟩ := ev ξ hx
    have normalized_ratio_eq_p := congrArg (fun u => eval_pair_root_height_bound_homogenization u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) norm_le_one_2
    simp only [sub_root_height_bound_homogenization, mul_root_height_bound_homogenization, pow_root_height_bound_homogenization, mv_poly_eval_sum_const, Polynomial.eval_pow] at normalized_ratio_eq_p
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h_deficiency_eq, e0, inverse_twelve_k_sq, eval_transformed_polynomial_formula_root_height_bound_homogenization hq ξ hx, eval_transformed_polynomial_formula_root_height_bound_homogenization h_b_le_n ξ hx, eval_transformed_polynomial_formula_root_height_bound_homogenization weight_data_result ξ hx,
      eval_transformed_polynomial_formula_root_height_bound_homogenization h_s_eq ξ hx, eval_transformed_polynomial_formula_root_height_bound_homogenization weight_data_inst ξ hx]
    set x := ξ (0, 0)
    have ceiling_quotient_formula : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have degree_formula_local_embedding_approximation : x ^ p * (x ^ matrix_dim) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← zmod_two_2]
      ring
    have unit_shift_lemma : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * normalized_ratio_eq_p + (Δ.eval _ ^ p * eval_pair_root_height_bound_homogenization q _ _) * ceiling_quotient_formula -
      (eval_pair_root_height_bound_homogenization b _ _ ^ p * eval_pair_root_height_bound_homogenization qs _ _ * eval_pair_root_height_bound_homogenization c _ _) * degree_formula_local_embedding_approximation - (eval_pair_root_height_bound_homogenization G _ _ * eval_pair_root_height_bound_homogenization h1 _ _) *
          unit_shift_lemma
  have etale_lifting_3 : pderiv_det ^ p * expand_u_to_mvpoly a (D - 2 * p) vanishing_of_t_entries - expand_u_to_mvpoly a matrix_dim b ^ p * expand_u_to_mvpoly a (D -
      (a + 1) * p) qs *
      wronskian_vanishing_order ^ p - expand_u_to_mvpoly a (p * δ + D - 2 * p) R' = eisenstein_series_bounds_2 * expand_u_to_mvpoly a (p * δ + D - 2 * p - a *
          N) h2 := by
    refine mv_polynomial_eq_of_eval_eq_on_nonzero_coord ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, int_mv_polynomial_eval, -, h_deficiency_eq⟩ := ev ξ hx
    have normalized_ratio_eq_p := congrArg (fun u => eval_pair_root_height_bound_homogenization u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_infimum
    simp only [sub_root_height_bound_homogenization, mul_root_height_bound_homogenization, pow_root_height_bound_homogenization, mv_poly_eval_sum_const, Polynomial.eval_pow] at normalized_ratio_eq_p
    simp only [map_sub, map_mul, map_pow]
    rw [h_deficiency_eq, e0, int_mv_polynomial_eval, eval_transformed_polynomial_formula_root_height_bound_homogenization h_weight_vanishing ξ hx, eval_transformed_polynomial_formula_root_height_bound_homogenization h_b_le_n ξ hx, eval_transformed_polynomial_formula_root_height_bound_homogenization weight_data_result ξ hx,
      eval_transformed_polynomial_formula_root_height_bound_homogenization h_weight_data_3 ξ hx, eval_transformed_polynomial_formula_root_height_bound_homogenization distributivity_eq ξ hx]
    set x := ξ (0, 0)
    have ceiling_quotient_formula : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have degree_formula_local_embedding_approximation : (x ^ matrix_dim) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← ext_2]
      ring
    have unit_shift_lemma : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * normalized_ratio_eq_p + (Δ.eval _ ^ p * eval_pair_root_height_bound_homogenization vanishing_of_t_entries _ _) * ceiling_quotient_formula -
      (eval_pair_root_height_bound_homogenization b _ _ ^ p * eval_pair_root_height_bound_homogenization qs _ _ * eval_pair_root_height_bound_homogenization (formal_derivative_x G) _ _ ^ p) * degree_formula_local_embedding_approximation - (eval_pair_root_height_bound_homogenization G _ _ *
          eval_pair_root_height_bound_homogenization h2 _ _) * unit_shift_lemma
  have root_height_eq : pderiv_det ^ p = expand_u_to_mvpoly a matrix_dim b ^ p * integer_vector_equiv ^ p + eisenstein_series_bounds_2 ^ p * expand_u_to_mvpoly a (δ - a * N) hb1 ^
      p := by
    rw [show pderiv_det = expand_u_to_mvpoly a matrix_dim b * integer_vector_equiv + eisenstein_series_bounds_2 * expand_u_to_mvpoly a (δ - a * N) hb1
        by linear_combination q_exists,
      add_pow_char, mul_pow, mul_pow]
  have key : pderiv_det ^ p * (expand_u_to_mvpoly a D q + expand_u_to_mvpoly a (D - (a + 1) * p) qs * binomial_type_polynomial p a +
        expand_u_to_mvpoly a (D - 2 * p) vanishing_of_t_entries * cross_difference_poly p) =
      expand_u_to_mvpoly a (p * δ + D) R + expand_u_to_mvpoly a (p * δ + D - 2 * p) R' * cross_difference_poly p +
        eisenstein_series_bounds_2 * (expand_u_to_mvpoly a (p * δ + D - a * N) h1 + expand_u_to_mvpoly a (p * δ + D - 2 * p - a * N) h2
            * cross_difference_poly p) +
        eisenstein_series_bounds_2 ^ p * (expand_u_to_mvpoly a (δ - a * N) hb1 ^ p * expand_u_to_mvpoly a (D - (a + 1) * p) qs *
            binomial_type_polynomial p a -
          ((a * N : ℕ) : mv_poly_fin3_fin2_root_height_bound_homogenization K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
            expand_u_to_mvpoly a matrix_dim b ^ p * expand_u_to_mvpoly a (D - (a + 1) * p) qs) +
        ideal_theory_coefficients * (x0 ^ p * expand_u_to_mvpoly a matrix_dim b ^ p * expand_u_to_mvpoly a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + cross_difference_poly p * etale_lifting_3 + (expand_u_to_mvpoly a (D - (a + 1) * p) qs * binomial_type_polynomial p
        a) * root_height_eq -
      (expand_u_to_mvpoly a matrix_dim b ^ p * expand_u_to_mvpoly a (D - (a + 1) * p) qs) * coeff_substitution
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : mv_poly_fin3_fin2_root_height_bound_homogenization K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (combined_weight a
        p) m →
        φ.IsWeightedHomogeneous (combined_weight a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : mv_poly_fin3_fin2_root_height_bound_homogenization K) ^ n).IsWeightedHomogeneous (combined_weight a p) (n *
            combined_weight a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (combined_weight a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : mv_poly_fin3_fin2_root_height_bound_homogenization K).IsWeightedHomogeneous (combined_weight a p)
            (combined_weight a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (combined_weight a p)
    have degree_upper_bound : (MvPolynomial.C (a : K) : mv_poly_fin3_fin2_root_height_bound_homogenization K) = (a : mv_poly_fin3_fin2_root_height_bound_homogenization K) := map_natCast _ _
    have hS1 : (binomial_type_polynomial p a : mv_poly_fin3_fin2_root_height_bound_homogenization K).IsWeightedHomogeneous (combined_weight a p) (p + p *
        a) := by
      rw [binomial_type_polynomial, ← degree_upper_bound]
      exact (wt (by simp [combined_weight, weight_vector_a_root_height_bound_homogenization]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [combined_weight, weight_vector_a_root_height_bound_homogenization]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (combined_weight a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have analytic_approx : (cross_difference_poly p : mv_poly_fin3_fin2_root_height_bound_homogenization K).IsWeightedHomogeneous (combined_weight a p) (2 * p) :=
        by
      rw [cross_difference_poly]
      exact (wt
          (by simp [combined_weight, weight_vector_a_root_height_bound_homogenization]; ring) ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [combined_weight, weight_vector_a_root_height_bound_homogenization]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((transformed_polynomial_weighted_homogeneous_root_height_bound_homogenization p weight_data_result).mul hS1)
    have eval_rename_sum_inr_eq_aeval_map := wt (n := D) (by omega) ((transformed_polynomial_weighted_homogeneous_root_height_bound_homogenization p h_weight_vanishing).mul analytic_approx)
    exact ((transformed_polynomial_weighted_homogeneous_root_height_bound_homogenization p hq).add e2).add eval_rename_sum_inr_eq_aeval_map
  ·
    obtain ⟨A1, hA1⟩ := divisibility_of_X_in_transformed_polynomial local_smoothness.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := divisibility_of_X_in_transformed_polynomial local_smoothness.2 (D + k) (e := p * δ + D - 2 * p)
      (by push_cast [Nat.cast_sub p_bound]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), eisenstein_series_bounds_2, ideal_theory_coefficients} := Ideal.subset_span (by simp)
    have h_in_ideal_span : eisenstein_series_bounds_2 ∈ Ideal.span {x0 ^ (D + k), eisenstein_series_bounds_2, ideal_theory_coefficients} := Ideal.subset_span (by simp)
    have h_coeff_in_span : ideal_theory_coefficients ∈ Ideal.span {x0 ^ (D + k), eisenstein_series_bounds_2, ideal_theory_coefficients} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_in_ideal_span))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_in_ideal_span p hp1))) (Ideal.mul_mem_right _ _ h_coeff_in_span)
  ·
    intro ξ h_intro_witness h_intro_16 hx _ h_matrix_eq hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, h_intro_witness, h_intro_16, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [eval_transformed_polynomial_formula_root_height_bound_homogenization h_s_eq ξ hx, eval_transformed_polynomial_formula_root_height_bound_homogenization h_weight_data_3 ξ hx] at hk'
    apply h_matrix_eq
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have pair_four_eq_neg_2 : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [pair_four_eq_neg_2] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * eval_pair_root_height_bound_homogenization R t0 s0 + eval_pair_root_height_bound_homogenization R' t0 s0 * MvPolynomial.eval ξ (cross_difference_poly p)) =
            0 := by
      linear_combination -hk'
    have reduction_coordinate_height_dichotomy := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination reduction_coordinate_height_dichotomy

end multivariate_polynomial_homogeneous.heights_valuations_kahler

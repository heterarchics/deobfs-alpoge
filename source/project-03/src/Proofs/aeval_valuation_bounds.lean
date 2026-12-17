module
public import Proofs.transcendental_frame_evaluation
public import Proofs.resultant_coprime_bound
public import Proofs.partial_derivative_polynomials
public import Proofs.valuation_divisor_bounds
public import Proofs.poly_degree_bounds_4

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) (A B : s.σ.Γ) {num den : X.F[X][Y]}
  (hnum : C.structure_degree_aeval_condition A num (C.ratio_of_coefficients A B 1 * C.derivative_aeval_at_gamma A))
  (hden : C.structure_degree_aeval_condition A den (C.ratio_of_coefficients A B 0 * C.derivative_aeval_at_gamma A))
include hnum hden

omit hnum hden in
private theorem discriminant_nonzero_perturbed_var_map_bounds : dual_derivation X.F (C.eval_at_gamma A) (C.eval_at_gamma B) ≠ 0 := by
  have hA' := ((C.affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition).transcendental
  have hA := transcendental_implies_valuation_condition X.convex_closure X.L hA'
  have hB := transcendental_implies_valuation_condition X.convex_closure X.L ((C.affine_open_contains_evaluation_range B).poly_c_g_satisfies_condition).transcendental
  intro h0
  have h1 := tangent_vector_chain_rule hA hB (algebraMap X.K X.L (C.eval_at_gamma A))
  rw [differential_at_tangent_vector_of_unit hA, ← commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L hA', h0, map_zero, zero_mul] at h1
  exact one_ne_zero h1
theorem aeval_factorization_perturbed_var_map_bounds :
    aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (ternary_op (C.G A) den num) =
      C.derivative_aeval_at_gamma A * (C.ratio_of_coefficients A B 0 * C.derivative_aeval_at_gamma A) ^ 2 * dual_derivation X.F (C.eval_at_gamma A) (C.eval_at_gamma B) := by
  have hp := (C.affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition
  have hd : dual_derivation X.F (C.eval_at_gamma A) (C.eval_at_gamma A) = 1 :=
    extension_data_valuation_ring_integral_closure.transcendental_self_distance_one X.convex_closure X.L hp.transcendental
  have homogeneous_poly_deriv_at_zero (u : X.F[X][Y]) : aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (binary_op (C.G A) u) =
      C.derivative_aeval_at_gamma A * dual_derivation X.F (C.eval_at_gamma A) (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) u) := by
    simpa [hd] using wronskian_bivariate_evaluation_identity_under_vanishing (dual_derivation X.F (C.eval_at_gamma A)) hp.aeval_eq_zero u
  obtain ⟨h_poly_coeff_nonneg, hP, -⟩ := (C.affine_open_contains_evaluation_range A).ne_zero_of_equiv
  obtain ⟨hB0, -, -⟩ := (C.affine_open_contains_evaluation_range B).ne_zero_of_equiv
  have hq : aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) num =
      C.eval_at_gamma B * aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) den := by
    rw [hnum.eq, hden.eq]
    simp only [ratio_of_coefficients, eval_at_gamma, ratio_first_second]
    field_simp
  simp only [ternary_op, map_sub, map_mul, homogeneous_poly_deriv_at_zero]
  rw [← hden.eq, hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem aeval_nonzero : aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (ternary_op (C.G A) den num) ≠ 0 := by
  obtain ⟨h_poly_coeff_nonneg, hP, -⟩ := (C.affine_open_contains_evaluation_range A).ne_zero_of_equiv
  obtain ⟨hB0, -, -⟩ := (C.affine_open_contains_evaluation_range B).ne_zero_of_equiv
  rw [C.aeval_factorization_perturbed_var_map_bounds A B hnum hden]
  refine mul_ne_zero (mul_ne_zero hP (pow_ne_zero _ (mul_ne_zero ?_ hP))) (C.discriminant_nonzero_perturbed_var_map_bounds A B)
  simp only [ratio_of_coefficients]
  exact div_ne_zero hB0 h_poly_coeff_nonneg

omit hnum hden in
private theorem valuation_bounded_on_mvpoly_eval {P : place_type_measure_minkowski_constructions X.convex_closure X.L} {t : X.L} (ht : P.1 t ≤ 1) (q : X.F[X]) :
    P.1 (aeval t q) ≤ 1 := by
  rw [← aeval_map_algebraMap X.convex_closure]
  exact valuation_polynomial_eval_bound_valuation_derivation_degree P ht _

omit hnum hden in
private theorem valuation_of_nonzero_is_one (P : place_type_measure_minkowski_constructions X.convex_closure X.L) {c : X.F} (hc : c ≠ 0) :
    P.1 (algebraMap X.F X.L c) = 1 := by
  have h0 : algebraMap X.F X.L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [P.v_as_polynomial_in_V h0, IsScalarTower.algebraMap_apply X.F X.convex_closure X.L, P.valuation_base_field_trivial, neg_zero, WithZero.exp_zero]

private theorem valuation_membership_inl (hlc : C.abbrev_inverse_coefficient A B ≠ 0) :
    (C.build_frame (.inl A)).is_integral_over_adjoin (aeval (C.eval_at_gamma A) ((C.abbrev_polynomial_in_X A * C.abbrev_scaled_polynomial A B) ^ (s.four_sigma_squared - 1)) /
      aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (ternary_op (C.G A) den num)) := by
  have hA : full_triple_polynomial_structure _ _ _ := C.affine_open_contains_evaluation_range A
  have hB : full_triple_polynomial_structure _ _ _ := C.affine_open_contains_evaluation_range B
  have h_24 := (C.affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition
  have hg := s.σ.two_le
  have hinj := map_injective _ (algebraMap X.F X.convex_closure).injective
  have hnA : ((C.G A).map (mapRingHom (algebraMap X.F X.convex_closure))).natDegree = s.σ.degree_param_map_ring_hom_group := by
    rw [natDegree_map_eq_of_injective hinj, (C.affine_open_contains_evaluation_range A).nat_degree_equals_A_degree hg]
    rfl
  have hn1 : 1 ≤ s.σ.degree_param_map_ring_hom_group := by simp only [hyperbolic_graph_data.degree_param_map_ring_hom_group]; omega
  have j_squared_eq_neg_one := C.aeval_nonzero A B hnum hden
  set J := aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (ternary_op (C.G A) den num) with left_kernel_of_one_minus_eps
  have hxA : algebraMap X.K X.L (C.eval_at_gamma A) = ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i) :=
    map_div₀ _ _ _
  have hyA : algebraMap X.K X.L (C.eval2_at_gamma A) = ratio_first_third fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i) :=
    map_div₀ _ _ _
  have hxB : algebraMap X.K X.L (C.eval_at_gamma B) = ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la B) i) :=
    map_div₀ _ _ _
  have complex_sign_to_zmod2 (q : X.F[X][Y]) : algebraMap X.K X.L (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) q) =
      aevalAeval (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
        (ratio_first_third fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i)) (q.map (mapRingHom (algebraMap X.F X.convex_closure))) := by
    rw [extension_data_valuation_ring_integral_closure.aeval_aeval_algebra_map_commute, hxA, hyA, extension_data_valuation_ring_integral_closure.aeval_aeval_map_ring_hom_compat]
  have every_mv_polynomial_is_bounded (q : X.F[X]) : algebraMap X.K X.L (aeval (C.eval_at_gamma A) q) =
      aeval (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i)) q := by
    rw [← hxA, aeval_algebraMap_apply]
  refine integral_from_valuation_comparison X.convex_closure X.L h_24.transcendental fun P hP => ?_
  have hx : P.1 (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i)) ≤ 1 := by
    rw [← hxA, ← place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg]
    exact hP
  have he : s.four_sigma_squared - 1 ≠ 0 := by
    simp only [graph_data_with_weight_condition.four_sigma_squared]
    have := Nat.one_le_pow 2 _ hn1
    omega
  rw [map_pow]
  rcases eq_or_ne (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A * C.abbrev_scaled_polynomial A B)) 0 with h0 | h0
  · rw [h0, zero_pow he, zero_div, map_zero]
    simp [place_type_measure_minkowski_constructions.valuation_log_val]
  have h_wronskian_norm_pos : algebraMap X.K X.L J ≠ 0 := (_root_.map_ne_zero _).2 j_squared_eq_neg_one
  have k_nonneg : algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A * C.abbrev_scaled_polynomial A B)) ≠ 0 :=
    (_root_.map_ne_zero _).2 h0
  rw [map_div₀, map_pow, place_type_measure_minkowski_constructions.valuation_div_brunn_minkowski_lattice P (pow_ne_zero _ k_nonneg) h_wronskian_norm_pos, place_type_measure_minkowski_constructions.valuation_pow_linear_recurrence_and_polynomial_bounds]
  have ha : 0 ≤ P.valuation_log_val (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A * C.abbrev_scaled_polynomial A B))) := by
    rw [place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg, every_mv_polynomial_is_bounded]
    exact valuation_bounded_on_mvpoly_eval hx _
  have h_j_le_integral : P.valuation_log_val (algebraMap X.K X.L J) ≤
      (s.four_sigma_squared - 1 : ℕ) * P.valuation_log_val (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A * C.abbrev_scaled_polynomial A B))) := by
    rcases ha.eq_or_lt with ha0 | imaginary_part_inequality
    · have hsplit : algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A * C.abbrev_scaled_polynomial A B)) =
          algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A)) *
            algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_scaled_polynomial A B)) := by
        rw [map_mul, map_mul]
      rw [hsplit] at k_nonneg
      have hr0 := left_ne_zero_of_mul k_nonneg
      have hm0 := right_ne_zero_of_mul k_nonneg
      have r_le_bound : 0 ≤ P.valuation_log_val (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A))) := by
        rw [place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg, every_mv_polynomial_is_bounded]
        exact valuation_bounded_on_mvpoly_eval hx _
      have remainder_bound : 0 ≤ P.valuation_log_val (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_scaled_polynomial A B))) := by
        rw [place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg, every_mv_polynomial_is_bounded]
        exact valuation_bounded_on_mvpoly_eval hx _
      have hsum := ha0
      rw [hsplit, P.valuation_mul_brunn_minkowski_lattice hr0 hm0] at hsum
      have hr1 : P.1 (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A))) = 1 := by
        rw [P.v_as_polynomial_in_V hr0, show P.valuation_log_val (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A))) = 0 by omega, neg_zero,
          WithZero.exp_zero]
      have hm1 : P.1 (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_scaled_polynomial A B))) = 1 := by
        rw [P.v_as_polynomial_in_V hm0, show P.valuation_log_val (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_scaled_polynomial A B))) = 0 by omega,
          neg_zero, WithZero.exp_zero]
      have hgA : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
          (ratio_first_third fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
          ((C.G A).map (mapRingHom (algebraMap X.F X.convex_closure))) P := by
        refine hA.half_module.resultant_nonvanishing_implies_property hx ?_
        rw [hnA, resultant_commutes_with_ring_map_linear_recurrence_and_polynomial_bounds, aeval_map_algebraMap, ← every_mv_polynomial_is_bounded]
        exact hr1
      have hχ : aevalAeval (C.eval_at_gamma A) (C.def_witt_vector_element_perturbed_var_map_bounds A B) (C.abbrev_bivariate_polynomial A B) = 0 :=
        (C.holds_for_perturbed_var_map_bounds A B).1.char_poly_annihilates
      have hχ' : aevalAeval (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
          (algebraMap X.K X.L (C.def_witt_vector_element_perturbed_var_map_bounds A B))
          ((C.abbrev_bivariate_polynomial A B).map (mapRingHom (algebraMap X.F X.convex_closure))) = 0 := by
        rw [extension_data_valuation_ring_integral_closure.aeval_aeval_map_ring_hom_compat, ← hxA, ← extension_data_valuation_ring_integral_closure.aeval_aeval_algebra_map_commute, hχ, map_zero]
      have h_nat_degree_bound_3 := ((C.build_frame (.inl A)).char_poly_monic_Frame (C.def_witt_vector_element_perturbed_var_map_bounds A B)).map (mapRingHom (algebraMap X.F X.convex_closure))
      have hlm : algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_scaled_polynomial A B)) =
          algebraMap X.F X.L (C.abbrev_inverse_coefficient A B) * algebraMap X.K X.L (aeval (C.eval_at_gamma A) ((C.abbrev_bivariate_polynomial A B).coeff 0)) := by
        show algebraMap X.K X.L (aeval (C.eval_at_gamma A) (Polynomial.C (C.abbrev_inverse_coefficient A B) * (C.abbrev_bivariate_polynomial A B).coeff 0)) = _
        rw [map_mul, aeval_C, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [hlm, map_mul, valuation_of_nonzero_is_one P hlc, one_mul] at hm1
      have hconst : P.1 (aeval (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
          (((C.abbrev_bivariate_polynomial A B).map (mapRingHom (algebraMap X.F X.convex_closure))).coeff 0)) = 1 := by
        rw [coeff_map, coe_mapRingHom, aeval_map_algebraMap, ← every_mv_polynomial_is_bounded]
        exact hm1
      have hunit := monic_poly_eval_norm_one h_nat_degree_bound_3 hχ' hx hconst
      rw [C.algebra_map_ratio_formula A B] at hunit
      have hgB := (hA.poly_eval_eq_one_iff_coprime_condition hB hnA hx).1 hunit
      have hW := derivative_product_identity hA hB hgA hgB
      have h_index_set_def : algebraMap X.K X.L J = aevalAeval (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
          (ratio_first_third fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
          (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.convex_closure)))) *
          ((algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la B) 0) / algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) 0)) *
            aevalAeval (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
              (ratio_first_third fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
              (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.convex_closure))))) ^ 2 *
          dual_derivation X.convex_closure (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) i))
            (ratio_first_second fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la B) i)) := by
        rw [left_kernel_of_one_minus_eps, C.aeval_factorization_perturbed_var_map_bounds A B hnum hden, map_mul, map_mul, map_pow, map_mul,
          commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L h_24.transcendental, hxA, hxB, derivative_map, ← complex_sign_to_zmod2, ratio_of_coefficients, map_div₀]
      have filtered_submodule_zero_2 : P.valuation_log_val (algebraMap X.K X.L J) = 0 := by
        rw [place_type_measure_minkowski_constructions.valuation_log_val, h_index_set_def, hW, WithZero.log_one, neg_zero]
      rw [filtered_submodule_zero_2, ← ha0, mul_zero]
    · have h_det_nonzero : poly_degree_le s.σ.degree_param_map_ring_hom_group den := by
        obtain ⟨N, hN, hT⟩ := C.exists_N_divisibility A B 0
        rwa [structure_degree_aeval_condition.unique_2 C A hden hN]
      have h_n_inl : poly_degree_le s.σ.degree_param_map_ring_hom_group num := by
        obtain ⟨N, hN, hT⟩ := C.exists_N_divisibility A B 1
        rwa [structure_degree_aeval_condition.unique_2 C A hnum hN]
      have hW := poly_degree_le.ternary_op ((C.affine_open_contains_evaluation_range A).good_polynomial_divisibility hg) h_det_nonzero h_n_inl
      have h_index_set_def := complex_sign_to_zmod2 (ternary_op (C.G A) den num)
      rw [← left_kernel_of_one_minus_eps] at h_index_set_def
      have hle := valuation_bound_aeval_polynomial hA.transcendental hA.element_in_module_of_valuation
        (hW.map (algebraMap X.F X.convex_closure)) (h_index_set_def ▸ h_wronskian_norm_pos) P
      rw [← h_index_set_def, ← hA.half_module.natDegree_eq, hnA] at hle
      have hpp : ((s.four_sigma_squared - 1 : ℕ) : ℤ) = 4 * (s.σ.degree_param_map_ring_hom_group : ℤ) ^ 2 - 1 := by
        simp only [graph_data_with_weight_condition.four_sigma_squared]
        have := Nat.one_le_pow 2 _ hn1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * s.σ.degree_param_map_ring_hom_group ^ 2)]
        ring
      rw [hpp]
      have n1_bound : (1 : ℤ) ≤ s.σ.degree_param_map_ring_hom_group := by exact_mod_cast hn1
      rw [show (8 * s.σ.g - 8 : ℕ) = s.σ.degree_param_map_ring_hom_group from rfl] at hle
      push_cast at hle
      have h_submodule_base_ge_one : 1 ≤ P.valuation_log_val (algebraMap X.K X.L (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A * C.abbrev_scaled_polynomial A B))) := imaginary_part_inequality
      have hm := mul_le_mul_of_nonneg_left h_submodule_base_ge_one (show (0 : ℤ) ≤ 4 * (s.σ.degree_param_map_ring_hom_group : ℤ) ^ 2 - 1 by nlinarith)
      nlinarith
  linarith

theorem existence_of_unit (hlc : C.abbrev_inverse_coefficient A B ≠ 0) :
    ∃ U, C.structure_degree_aeval_condition A U (aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A ^ s.four_sigma_squared * C.abbrev_scaled_polynomial A B ^ s.four_sigma_squared) /
      aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (ternary_op (C.G A) den num)) := by
  have h_24 := (C.affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition
  have hn := (C.affine_open_contains_evaluation_range A).nat_degree_equals_A_degree s.σ.two_le
  have hn1 : 1 ≤ s.σ.degree_param_map_ring_hom_group := by have := s.σ.two_le; simp only [hyperbolic_graph_data.degree_param_map_ring_hom_group]; omega
  obtain ⟨N, -, hN⟩ := Frame.is_integral_over_adjoin.frame_derivative_decomposition (η := C.build_frame (.inl A)) (y := C.eval2_at_gamma A)
    (G := C.G A) h_24 (C.valuation_membership_inl A B hnum hden hlc)
  obtain ⟨U', V, hUV⟩ := bezout_identity_for_resultant (G := C.G A) (n := s.σ.degree_param_map_ring_hom_group) (by omega) hn.le
  refine ⟨(N * V * Polynomial.C (C.abbrev_scaled_polynomial A B)) %ₘ C.G A, ?_⟩
  convert C.mod_G_satisfies A (N * V * Polynomial.C (C.abbrev_scaled_polynomial A B)) using 1
  have hUV' := congrArg (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A)) hUV
  rw [map_add, map_mul, map_mul, h_24.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  change aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N = _ * C.derivative_aeval_at_gamma A at hN
  obtain ⟨q, hq⟩ : ∃ q, s.four_sigma_squared = q + 1 := ⟨s.four_sigma_squared - 1, by
    simp only [graph_data_with_weight_condition.four_sigma_squared]; have := Nat.one_le_pow 2 _ hn1; omega⟩
  have hd : aeval (C.eval_at_gamma A) (C.abbrev_polynomial_in_X A) = C.derivative_aeval_at_gamma A * aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) V := hUV'.symm
  rw [map_mul (aevalAeval _ _) (N * V), map_mul (aevalAeval _ _) N V, aevalAeval_C, hN, hq, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, hd]
  ring


end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

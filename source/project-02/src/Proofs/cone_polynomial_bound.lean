module
public import Proofs.aeval_valuation_bounds
public import Proofs.weight_ring_hom_compat
public import Proofs.cross_ratio_discriminant_identity
public import Proofs.eval_divisibility_vanishing

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (basis_count_formula s.σ.g d) → X.K} {C : global_covering_structure la X e} {A B : s.σ.Γ}
  {f : fiber_index_type s.σ.g → X.K} {b : coefficient_data s X.F} {P : pair_data_linear_recurrence_and_polynomial_bounds X.F}

theorem structure_main_properties.cone_projection_eq (h : C.structure_main_properties A B P) : P.def_pushforward_compose_group = C.abbrev_scaled_polynomial A B := by
  rw [pair_data_linear_recurrence_and_polynomial_bounds.def_pushforward_compose_group, h.eqn, h.lcInv]

theorem structure_main_properties.cone_membership_from_bound (h : C.structure_main_properties A B P) (hb : C.ring_aut_extension_structure f b)
    (hm : coeff_one_and_degree_le (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group) (C.abbrev_scaled_polynomial A B)) : P.validity_conditions_ring_homomorphism_compatibility b A B s.four_sigma_squared := by
  obtain ⟨hgA, shift_span_pair_third, hδ⟩ := (C.affine_open_contains_evaluation_range A).map_ne_zero_2
  obtain ⟨hgB, -, -⟩ := (C.affine_open_contains_evaluation_range B).map_ne_zero_2
  have h_delta_prime_bound : dual_derivation X.F X.x (C.eval_at_gamma A) ≠ 0 := hδ
  have eq_inv_right : transcendental_pair_structure (C.eval_at_gamma A) (C.eval2_at_gamma A) (C.G A) := (C.affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition
  obtain ⟨t, -, ht⟩ := hb.local_deriv_bound
  have key : ∀ c' j, aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (b.index_zero_index_type_constructors_3 A (s.σ.s c' j)) =
      t • triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c') j * C.jensen_bihomomorphism A ^ (4 * s.σ.degree_param_map_ring_hom_group) / dual_derivation X.F X.x (C.eval_at_gamma A) ^ 4 :=
    fun c' j => by rw [eq_div_iff (pow_ne_zero _ hδ)]; exact ht A c' j
  have total_coeff_degree : (C.build_frame (.inl A)).frame_degree = s.σ.degree_param_map_ring_hom_group := by
    rw [C.equals_sigma_times]; simp [graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types]
  have hn : 1 ≤ s.σ.degree_param_map_ring_hom_group := by have := s.σ.two_le; simp only [hyperbolic_graph_data.degree_param_map_ring_hom_group]; omega
  refine ⟨?fraction, h.nonzero, ?polar, ?wronskian, ?coeff_one_degree_le_3, ?coeff_degree_bound, ?eqn, ?discriminant_of_polynomial, h.bezout_identity_polynomial⟩
  case fraction =>
    rw [hb.eqn_poly A, ← eq_inv_right.aeval_eq_zero_iff_fixed_point]
    simp only [map_sub, map_mul, h.den.eq, h.num.eq, key, ratio_of_coefficients, Algebra.smul_def]
    field_simp
    ring
  case polar =>
    rw [hb.eqn_poly A, ← eq_inv_right.aeval_eq_zero_iff_fixed_point]
    simp only [map_sub, map_mul, map_pow, h.polar.eq, aevalAeval_C]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ shift_span_pair_third), sub_self]
  case wronskian =>
    rw [hb.eqn_poly A, ← eq_inv_right.aeval_eq_zero_iff_fixed_point]
    simp only [map_sub, map_mul, aevalAeval_C]
    rw [h.wronskian.eq, mul_div_cancel₀ _ (C.aeval_nonzero A B h.num h.den), map_mul, sub_self]
  case coeff_one_degree_le_3 =>
    rw [h.eqn]
    refine ⟨?_, (Frame.natDegree_eq_2 _).trans_le total_coeff_degree.le⟩
    have := (Frame.char_poly_monic_Frame (η := C.build_frame (.inl A)) (C.def_witt_vector_element_perturbed_var_map_bounds A B)).coeff_natDegree
    rwa [Frame.natDegree_eq_2, total_coeff_degree] at this
  case coeff_degree_bound =>
    intro j
    have := (C.holds_for_perturbed_var_map_bounds A B).char_poly_coeff_degree_bound j
    rw [total_coeff_degree] at this
    rw [h.eqn]
    exact this
  case discriminant_of_polynomial =>
    rw [h.cone_projection_eq]; exact hm
  case eqn =>
    set n := s.σ.degree_param_map_ring_hom_group with n_def
    set r := C.def_witt_vector_element_perturbed_var_map_bounds A B with h_r_def
    set z := aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (b.index_zero_index_type_constructors_3 A (s.σ.s A 0)) with z_def_2
    have hsum : ∑ j ∈ Finset.range (n + 1), aeval (C.eval_at_gamma A) ((C.abbrev_bivariate_polynomial A B).coeff j) * r ^ j = 0 := by
      have h0 := (C.holds_for_perturbed_var_map_bounds A B).1.char_poly_annihilates
      rw [as_sum_range_C_mul_X_pow ((C.build_frame (.inl A)).charpoly_monomial_sum (C.def_witt_vector_element_perturbed_var_map_bounds A B)), Frame.natDegree_eq_2,
        total_coeff_degree] at h0
      simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y] at h0
      exact h0
    have every_mv_polynomial_is_bounded : aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (s.σ.aux_poly b.eqn_poly (b.index_zero_index_type_constructors_3 A) B) =
        aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (b.index_zero_index_type_constructors_3 A (s.σ.s B 0)) ^ (n - 1) * C.jensen_bihomomorphism B := by
      rw [hyperbolic_graph_data.aux_poly, hyperbolic_graph_data.eval_sigma_transform (u := C.eval_at_gamma B) (v := C.eval2_at_gamma B) ?_ ?_
        (hyperbolic_graph_data.poly_c_degree_le b.core B).bounded_complexity_derivative]
      · have hBe := hb.eqn_poly B
        simp only [coefficient_data.eqn_poly] at hBe
        rw [hBe, ← n_def]
      · rw [key, key]; simp only [eval_at_gamma, ratio_first_second, Algebra.smul_def]; field_simp
      · rw [key, key]; simp only [eval2_at_gamma, ratio_first_third, Algebra.smul_def]; field_simp
    have hap : aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (b.index_zero_index_type_constructors_3 A (s.σ.s B 0)) *
        aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (s.σ.aux_poly b.eqn_poly (b.index_zero_index_type_constructors_3 A) B) = r * z ^ n := by
      rw [every_mv_polynomial_is_bounded, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, h_r_def, z_def_2, def_witt_vector_element_perturbed_var_map_bounds, ratio_of_coefficients, key,
        key, ← n_def]
      simp only [Algebra.smul_def, div_pow, mul_pow]
      field_simp
    rw [hb.eqn_poly A, ← eq_inv_right.aeval_eq_zero_iff_fixed_point, h.eqn, map_sum]
    calc _ = ∑ j ∈ Finset.range (n + 1), aeval (C.eval_at_gamma A) ((C.abbrev_bivariate_polynomial A B).coeff j) * r ^ j * z ^ (n * n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have z_decomposition : z ^ (n * n) = z ^ (n * j) * z ^ (n * (n - j)) := by
            rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hj']
          rw [map_mul, map_mul, map_pow, aevalAeval_C, map_pow, ← z_def_2, map_mul, hap, z_decomposition, mul_pow, ← pow_mul]
          ring
      _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

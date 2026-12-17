module
public import Proofs.witt_vector_coefficient_ratios
public import Proofs.trace_coefficient_formula
public import Proofs.resultant_charpoly_norm

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem Frame.frame_preserves_aeval {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.is_integral_over_adjoin y) (P : F[X][Y]) : η.is_integral_over_adjoin (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (hy.pow n)
    have hmem : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin F {η.T}))

theorem Frame.is_integral_over_adjoin.frame_derivative_decomposition {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {η : Frame F K} {y : K} {G : F[X][Y]} (h : transcendental_pair_structure η.T y G) {u : K} (hu : η.is_integral_over_adjoin u) :
    ∃ N : F[X][Y], N.degree < G.natDegree ∧ aevalAeval η.T y N = u * aevalAeval η.T y (derivative G) := by
  have hy : η.is_integral_over_adjoin y := Frame.membership_iff_monic_bivariate_vanishing.2 ⟨G, h.monic, h.aeval_eq_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsSeparable F⟮η.T⟯ K := Algebra.IsSeparable.of_integral _ _
  have key := mul_aeval_derivative_trace_expansion (K := F⟮η.T⟯) h.power_basis_setup_adjoin_top u
  rw [h.power_basis_setup_minpoly_eq, h.monic.natDegree_map] at key
  have hw : ∀ j, η.is_integral_over_adjoin (u * aevalAeval η.T y (divX_iterate G j)) := fun j =>
    IsIntegral.mul hu (Frame.frame_preserves_aeval hy _)
  refine ⟨∑ j ∈ Finset.range G.natDegree,
    monomial j (η.trace_polynomial (u * aevalAeval η.T y (divX_iterate G j))), ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact coeff_monomial_of_ne _ (by omega)
  · rw [← aeval_aeval_map_compat η.T y (derivative G), ← derivative_map, key, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [divX_iterate_map_commutes, aeval_aeval_map_compat, Frame.is_integral_over_adjoin.trace_eq_aeval_minpoly (hw j),
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    congr 1
    rw [← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]

private theorem aeval_gen_injective_Frame_3 {F K : Type} [Field F] [Field K] [Algebra F K] {x : K}
    (hx : Transcendental F x) : Function.Injective (aeval (R := F) (AdjoinSimple.gen F x)) := by
  refine Function.Injective.of_comp (f := algebraMap F⟮x⟯ K) ?_
  convert transcendental_iff_injective.1 hx using 1
  ext p
  rw [Function.comp_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) (A B : s.σ.Γ)

private theorem poly_c_g_satisfies_condition (c : s.σ.Γ) : transcendental_pair_structure (C.eval_at_gamma c) (C.eval2_at_gamma c) (C.G c) :=
  (C.affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition

private theorem poly_G_nat_degree (c : s.σ.Γ) : (C.G c).natDegree = s.σ.degree_param_map_ring_hom_group :=
  (C.affine_open_contains_evaluation_range c).nat_degree_equals_A_degree s.σ.two_le

theorem exists_N_divisibility (j : Fin 3) :
    ∃ N, C.structure_degree_aeval_condition A N (C.ratio_of_coefficients A B j * C.derivative_aeval_at_gamma A) ∧ poly_degree_le s.σ.degree_param_map_ring_hom_group N := by
  have hB : full_triple_polynomial_structure _ _ _ := C.affine_open_contains_evaluation_range B
  have hs : triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la B) j ∈ X.core_K_indexed 4 := hB.mem j
  obtain ⟨N, hN, hT, he⟩ := (C.affine_open_contains_evaluation_range A).exists_r_mu_bound s.σ.two_le hs
  exact ⟨N, ⟨hN, he.symm⟩, hT⟩

theorem structure_degree_aeval_condition.unique_2 {N N' : X.F[X][Y]} {u : X.K} (h : C.structure_degree_aeval_condition A N u)
    (h' : C.structure_degree_aeval_condition A N' u) : N = N' := by
  refine sub_eq_zero.1 ((C.poly_c_g_satisfies_condition A).power_basis_linear_independence ?_ (by rw [map_sub, h.eq, h'.eq, sub_self]))
  rw [C.poly_G_nat_degree A]
  exact (degree_sub_le _ _).trans_lt (max_lt h.degree_lt h'.degree_lt)

theorem mod_G_satisfies (N : X.F[X][Y]) :
    C.structure_degree_aeval_condition A (N %ₘ C.G A) (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N) := by
  have hp := C.poly_c_g_satisfies_condition A
  refine ⟨?_, ?_⟩
  · rw [← C.poly_G_nat_degree A]
    exact (degree_modByMonic_lt N hp.monic).trans_eq (degree_eq_natDegree hp.monic.ne_zero)
  · conv_rhs => rw [← modByMonic_add_div N (C.G A)]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]

theorem algebra_map_ratio_formula : algebraMap X.K X.L (C.def_witt_vector_element_perturbed_var_map_bounds A B) =
    scaled_derivative_evaluation (fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la B) i))
      ((C.G B).map (mapRingHom (algebraMap X.F X.convex_closure))) /
        algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) 0) ^ s.σ.degree_param_map_ring_hom_group := by
  rw [scaled_derivative_evaluation, natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_closure).injective),
    C.poly_G_nat_degree B, derivative_map, extension_data_valuation_ring_integral_closure.aeval_aeval_map_ring_hom_compat, ratio_first_second, ratio_first_third, ← map_div₀, ← map_div₀,
    ← extension_data_valuation_ring_integral_closure.aeval_aeval_algebra_map_commute, def_witt_vector_element_perturbed_var_map_bounds, ratio_of_coefficients, map_mul, map_pow, map_div₀, div_pow,
    div_mul_eq_mul_div]
  rfl

theorem holds_for_perturbed_var_map_bounds : (C.build_frame (.inl A)).frame_condition_D s.σ.degree_param_map_ring_hom_group (C.def_witt_vector_element_perturbed_var_map_bounds A B) := by
  refine Frame.approximation_bound_implies_relation X.convex_closure X.L fun P => ?_
  have hA : full_triple_polynomial_structure _ _ _ := C.affine_open_contains_evaluation_range A
  have hB : full_triple_polynomial_structure _ _ _ := C.affine_open_contains_evaluation_range B
  have hmem := hB.resultant_in_scaled_module
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_closure).injective),
    C.poly_G_nat_degree B] at hmem
  have h2 := (hA.membership_scaled_division s.σ.degree_param_map_ring_hom_group _).1 hmem
  rw [← C.algebra_map_ratio_formula A B, ratio_first_second, ← map_div₀] at h2
  change algebraMap X.K X.L (C.def_witt_vector_element_perturbed_var_map_bounds A B) ∈
    bounded_element_submodule ((s.σ.degree_param_map_ring_hom_group : ℤ) • (monomial_weight X.convex_closure (algebraMap X.K X.L (C.build_frame (.inl A)).T))⁻) at h2
  set a := P.valuation_log_val (algebraMap X.K X.L (C.build_frame (.inl A)).T)
  have exists_orthogonal_nilpotent_element : min 0 a = -max (-a) 0 := by omega
  rcases eq_or_ne (algebraMap X.K X.L (C.def_witt_vector_element_perturbed_var_map_bounds A B)) 0 with h0 | h0
  · rw [h0, place_type_measure_minkowski_constructions.valuation_log_val, map_zero, WithZero.log_zero, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (min_le_left _ _)
  · have h3 := (mem_bounded_iff_valuation_lower_bound h0).1 h2 P
    rw [Finsupp.smul_apply, smul_eq_mul, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, valuation_of_element] at h3
    rw [exists_orthogonal_nilpotent_element]
    linarith

theorem resultant_coefficient_identity {N : X.F[X][Y]} (hN : C.structure_degree_aeval_condition A N (C.def_witt_vector_element_perturbed_var_map_bounds A B * C.derivative_aeval_at_gamma A)) :
    (-1) ^ s.σ.degree_param_map_ring_hom_group * (C.abbrev_bivariate_polynomial A B).coeff 0 * C.abbrev_polynomial_in_X A =
      resultant (C.G A) N s.σ.degree_param_map_ring_hom_group s.σ.degree_param_map_ring_hom_group := by
  have hp := C.poly_c_g_satisfies_condition A
  have hreg : (C.build_frame (.inl A)).is_integral_over_adjoin (C.def_witt_vector_element_perturbed_var_map_bounds A B) := (C.holds_for_perturbed_var_map_bounds A B).1
  have total_coeff_degree : (C.build_frame (.inl A)).intermediate_bound = s.σ.degree_param_map_ring_hom_group := by
    rw [equals_sigma_times, graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types, Sum.elim_inl, mul_one]
  have hnorm : Algebra.norm X.F⟮C.eval_at_gamma A⟯ (C.def_witt_vector_element_perturbed_var_map_bounds A B) =
      (-1) ^ s.σ.degree_param_map_ring_hom_group * aeval (AdjoinSimple.gen X.F (C.eval_at_gamma A)) ((C.abbrev_bivariate_polynomial A B).coeff 0) := by
    have := hreg.norm_eq_determinant
    rw [total_coeff_degree] at this
    exact this
  have hres := hp.aeval_resultant_eq_norm N (natDegree_le_of_degree_le hN.degree_lt.le)
  have hdisc := hp.aeval_resultant_eq_norm (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.poly_G_nat_degree A] at hres hdisc
  rw [hN.eq, map_mul, hnorm] at hres
  apply aeval_gen_injective_Frame_3 hp.transcendental
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hres]
  rw [← hdisc]
  rfl

theorem mordell_discriminant_nonzero : C.abbrev_polynomial_in_X A ≠ 0 := by
  intro h0
  have hp := C.poly_c_g_satisfies_condition A
  have := hp.finite_dimensional_extension_adjoin_eval_coefficients
  have hdisc := hp.aeval_resultant_eq_norm (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.poly_G_nat_degree A] at hdisc
  change aeval _ (C.abbrev_polynomial_in_X A) = _ at hdisc
  rw [h0, map_zero] at hdisc
  exact Algebra.norm_ne_zero_iff.2 (C.affine_open_contains_evaluation_range A).ne_zero_of_equiv.2.1 hdisc.symm

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

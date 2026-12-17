import Proofs.ultrafilter_diophantine_bound
import Proofs.gauss_sum_valuation_bounds
import Proofs.bilinear_form_shift_operator

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (polynomial_growth_bound_gauss_sum_identities norm_le_total_norm eval2_ring_hom_compatibility)

theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (h3 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (f2 : bilinear_form_shift_operator.zmod_two) (weight_div_mul_left : trivial_function_construction) : degree_bound_or_galois := by
  rintro D C ζ epsilon_M m n ⟨ce, modular_form_norm_estimates⟩
  obtain ⟨c, hC⟩ := weight_div_mul_left D C
  obtain ⟨e, he⟩ := polynomial_growth_bound_gauss_sum_identities m ce (|c| * (C.r 3 + 1))
  refine ⟨e, fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ monic_weighted_homogeneous_structure hX hY transfer_structure_embedding_tower_proportionality W hW p hp ⟨q, a, q0, q_bracket_bound, ha⟩ => ?_⟩
  obtain ⟨⟨hz, hr⟩, φ, f1, h_witness_24⟩ := transfer_structure_embedding_tower_proportionality.special_mu_set p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, fin_succ_equiv_apply]
  have boolean_component_weight : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_map_mul φ (natCast_mem _ N) (transfer_structure_embedding_tower_proportionality.bas.2 i), matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val_phi_nat_cast, h_witness_24]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h3 _ L T monic_weighted_homogeneous_structure.basis _ (monic_weighted_homogeneous_structure.hs i).1
      have ackermann_bound_by_A := eval2_ring_hom_compatibility φ (monic_weighted_homogeneous_structure.hs i).val_in_ring_of_int (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, boolean_component_weight] at ackermann_bound_by_A
      have := matrix_quadratic_form_bounds.torus_fourier_theta_series.scaled_root_integrality_and_degree_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a_le_t_minus_invR_times_J_with_Q _ _ (one_le_pow₀ one_le_two) (monic_weighted_homogeneous_structure.hs i) k)).1) _ ackermann_bound_by_A
      exact ⟨this.1, this.2.trans (a2 ▸ norm_le_total_norm monic_weighted_homogeneous_structure i)⟩
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := matrix_quadratic_form_bounds.torus_fourier_theta_series.finite_dimensional_field_containing_integral_elements _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast monic_weighted_homogeneous_structure.pos.ne')
  have pair_four_eq_neg_2 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (unit_shift_lemma i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have opaque_X_property_from_group_data : C.monotone_predicate_le k x := ⟨hτ, matrix_right_inverse, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ pair_four_eq_neg_2 _) epsilon_M.2, fun c c₁ => by
    have := div_mem (pair_four_eq_neg_2 (I.u false c)) (pair_four_eq_neg_2 (I.u false c₁))
    rwa [hr c, hr c₁, proportional_entries_from, proportional_entries_from, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.bounded_growth_embeddings k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← proportional_entries_from, ← hr c, mul_assoc]
    refine ⟨unit_shift_lemma _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have e2_matrix_product : ∀ x ∈ integral_closure_with_rationals T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.for_all_F_S _ hx, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.for_all_F_S _ hx]; rfl
    have bound_iterated := (monic_weighted_homogeneous_structure.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [e2_matrix_product _ (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [e2_matrix_product _ (monic_weighted_homogeneous_structure.hs _).val_in_ring_of_int, boolean_component_weight] at bound_iterated
    have k_leq_R_bound : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (bound_iterated.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, shift_two⟩ := he X Y _ W hX hY hW (by simpa using matrix_left_inverse)
  refine ⟨(modular_form_norm_estimates _ k _ opaque_X_property_from_group_data ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨eta_pos, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (base_three_property_automorphism_valuation_transfer C).model.Z_F_family x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (product_norm_inequality_automorphism_valuation_transfer t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (shift_two.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) eta_pos (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((base_three_property_automorphism_valuation_transfer C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)

end almost_complex_lattice_automorphic.H.E

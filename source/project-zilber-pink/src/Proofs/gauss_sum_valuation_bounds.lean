import Proofs.gauss_sum_multiplicativity
import Proofs.diophantine_quadratic_form_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym restrict_upper transcendence_flatness_framework full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action upper_to_real_block)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (IC over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting lattice_reindexing_linear_maps integer_matrix_properties)
variable {g M m n : ℕ}

theorem polynomial_growth_bound_gauss_sum_identities (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have bound_iterated : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have k_leq_R_bound : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have card_le_two_pow_T : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have block_matrix_assembly : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (torus_fourier_theta_series.power_le_exp_ge_two (by positivity) bound_iterated m)
  have le_two_pow_T : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := torus_fourier_theta_series.add_apply_2 hW bound_iterated (torus_fourier_theta_series.group_element_mul hW (by positivity) card_le_two_pow_T (torus_fourier_theta_series.group_element_mul hW h3 bound_iterated k_leq_R_bound))
  have poly_struct_invariance : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨torus_fourier_theta_series.strict_mono_iff hW (torus_fourier_theta_series.power_le_exp_ge_two (by positivity) (torus_fourier_theta_series.add_apply_2 hW (torus_fourier_theta_series.add_apply_2 hW block_matrix_assembly le_two_pow_T) card_le_two_pow_T) c) (Nat.le_add_right _ _),
    torus_fourier_theta_series.strict_mono_iff hW (torus_fourier_theta_series.group_element_mul hW (by positivity) (hk.trans (torus_fourier_theta_series.power_ge_self hW k))
      (torus_fourier_theta_series.add_apply_2 hW (torus_fourier_theta_series.group_element_mul hW (by positivity) (torus_fourier_theta_series.add_apply_2 hW block_matrix_assembly poly_struct_invariance) le_two_pow_T) poly_struct_invariance)) (Nat.le_add_left _ _)⟩
theorem norm_le_total_norm {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : integral_closure_with_rationals T →+* F} (monic_weighted_homogeneous_structure : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (i : Fin m) : linear_recurrence_and_polynomial_bounds.degree_2 T (N * ξ i) ≤ X := by
  have := monic_weighted_homogeneous_structure.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := kernel_sub T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (kernel_sub T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := kernel_sub T) a).trans monic_weighted_homogeneous_structure.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem eval2_ring_hom_compatibility {σ L : Type} [Field L] {T : σ → L} (φ : integral_closure_with_rationals T →+* ℂ) {a : L} (h : a ∈ integral_closure_with_rationals T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, eval_ring_hom_transcendence_valuation_bounds_3 T f ∈ integral_closure_with_rationals T := linear_recurrence_and_polynomial_bounds.aeval_in_subfield (integral_closure_with_rationals T) (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T)
  rw [Polynomial.eval₂_eq_sum_range, linear_recurrence_and_polynomial_bounds.val_phi_finset_sum φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), linear_recurrence_and_polynomial_bounds.val_phi_zero] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [linear_recurrence_and_polynomial_bounds.val_map_mul φ (h2 _) (pow_mem h k), linear_recurrence_and_polynomial_bounds.adjoin_aeval_eq, linear_recurrence_and_polynomial_bounds.val_map_pow φ h, linear_recurrence_and_polynomial_bounds.val_phi_aeval φ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T)]; rfl

theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (choice_q_H_pi_bound : symplectic_action_axiom) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (analytic_zeta_polynomial_dependence_result : gaussian_sum_period_domain.form_preservation_diophantine) (integer_null_vector_existence_result : gaussian_sum_period_domain.dvr_uniformizer_order) : degree_bound_or_galois := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, cartan_matrix_condition⟩, -⟩, -, ce, modular_form_norm_estimates⟩
  obtain ⟨C, hC⟩ := integer_null_vector_existence_result g M c' 𝒯 cartan_matrix_condition c1
  obtain ⟨e, he⟩ := polynomial_growth_bound_gauss_sum_identities m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ monic_weighted_homogeneous_structure hX hY transfer_structure_embedding_tower_proportionality W hW p hp ⟨q, a, q0, q_bracket_bound, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := transfer_structure_embedding_tower_proportionality.special_mu_set p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, fin_succ_equiv_apply]
  have boolean_component_weight : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [linear_recurrence_and_polynomial_bounds.val_map_mul φ (natCast_mem _ N) (mem_of_int_mul monic_weighted_homogeneous_structure.pos (monic_weighted_homogeneous_structure.hs i).1), linear_recurrence_and_polynomial_bounds.val_phi_nat_cast, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h3 _ L T monic_weighted_homogeneous_structure.basis _ (monic_weighted_homogeneous_structure.hs i).1
      have ackermann_bound_by_A := eval2_ring_hom_compatibility φ (monic_weighted_homogeneous_structure.hs i).val_in_ring_of_int (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, boolean_component_weight] at ackermann_bound_by_A
      have := torus_fourier_theta_series.scaled_root_integrality_and_degree_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a_le_t_minus_invR_times_J_with_Q _ _ (one_le_pow₀ one_le_two) (monic_weighted_homogeneous_structure.hs i) k)).1) _ ackermann_bound_by_A
      exact ⟨this.1, this.2.trans (a2 ▸ norm_le_total_norm monic_weighted_homogeneous_structure i)⟩
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := torus_fourier_theta_series.finite_dimensional_field_containing_integral_elements _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast monic_weighted_homogeneous_structure.pos.ne')
  have pair_four_eq_neg_2 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (unit_shift_lemma i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have opaque_X_property_from_group_data : gaussian_sum_period_domain.monotone_predicate_le M k (sum_deriv_f_eval p.2) := ⟨hτ, matrix_right_inverse, hz ▸ pair_four_eq_neg_2 _, fun c₁ c => by
    have := div_mem (pair_four_eq_neg_2 (I.u c)) (pair_four_eq_neg_2 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, growth_factor_growth_sequence_moments, growth_factor_growth_sequence_moments, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : gaussian_sum_period_domain.bounded_growth_embeddings M k (sum_deriv_f_eval p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / rational_theta_series M (sum_deriv_f_eval p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← growth_factor_growth_sequence_moments, ← (hr c).1, mul_assoc]
    refine ⟨unit_shift_lemma _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have e2_matrix_product : ∀ x ∈ integral_closure_with_rationals T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [linear_recurrence_and_polynomial_bounds.for_all_F_S _ hx, linear_recurrence_and_polynomial_bounds.for_all_F_S _ hx]; rfl
    have bound_iterated := (monic_weighted_homogeneous_structure.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [e2_matrix_product _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [e2_matrix_product _ (monic_weighted_homogeneous_structure.hs _).val_in_ring_of_int, boolean_component_weight] at bound_iterated
    have k_leq_R_bound : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (bound_iterated.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, shift_two⟩ := he X Y _ W hX hY hW (by simpa using matrix_left_inverse)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := modular_form_norm_estimates _ k _ opaque_X_property_from_group_data ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := (analytic_zeta_polynomial_dependence_result g γ _).2 M c' 𝒯 k cartan_matrix_condition hM opaque_X_property_from_group_data
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [upper_to_real_block, show sym (extend_action γ (extract_bool_block false p.2.1)) = _ from sym_is_symm_inv (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).1.1]
  exact ((hC _ k _ (reduced_tau_conditions_bounds.shrinking_constant_preserves_property hγ c2 c1.le) i_two_ge_one (inv_gamma_mul_eq_one _ ho) i j).trans shift_two).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end matrix_quadratic_form_bounds.number_theoretic_transfer.R

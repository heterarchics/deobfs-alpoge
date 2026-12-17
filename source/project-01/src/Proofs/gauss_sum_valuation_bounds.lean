import Proofs.gauss_sum_multiplicativity
import Proofs.diophantine_quadratic_form_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym main_result_3_2 transcendence_flatness_framework product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action upper_to_real_block)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (IC over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence lattice_reindexing_linear_maps T_structure)
variable {g M m n : ℕ}

theorem polynomial_growth_bound_gauss_sum_identities (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have box_power : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have box_scalar_multiple : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have card_le_two_pow_threshold : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have complex_expression_le_bound : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (torus_fourier_theta_series.power_le_exp_ge_two (by positivity) box_power m)
  have bound_le_two_pow_threshold : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := torus_fourier_theta_series.sum_le_exp_ge_two hW box_power (torus_fourier_theta_series.submodule_power_mul hW (by positivity) card_le_two_pow_threshold (torus_fourier_theta_series.submodule_power_mul hW h3 box_power box_scalar_multiple))
  have poly_struct_invariance : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨torus_fourier_theta_series.shift_le_iff hW (torus_fourier_theta_series.power_le_exp_ge_two (by positivity) (torus_fourier_theta_series.sum_le_exp_ge_two hW (torus_fourier_theta_series.sum_le_exp_ge_two hW complex_expression_le_bound bound_le_two_pow_threshold) card_le_two_pow_threshold) c) (Nat.le_add_right _ _),
    torus_fourier_theta_series.shift_le_iff hW (torus_fourier_theta_series.submodule_power_mul hW (by positivity) (hk.trans (torus_fourier_theta_series.k_le_two_r_pow_k hW k))
      (torus_fourier_theta_series.sum_le_exp_ge_two hW (torus_fourier_theta_series.submodule_power_mul hW (by positivity) (torus_fourier_theta_series.sum_le_exp_ge_two hW complex_expression_le_bound poly_struct_invariance) bound_le_two_pow_threshold) poly_struct_invariance)) (Nat.le_add_left _ _)⟩
theorem defect_le_self_pairing {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : integral_closure_with_rationals T →+* F} (monomial_map_structure : cone_data_transcendence_cone_existence S X Z T ξ ev N) (i : Fin m) : linear_recurrence_and_polynomial_bounds.degree_2 T (N * ξ i) ≤ X := by
  have := monomial_map_structure.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := kernel_sub T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (kernel_sub T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := kernel_sub T) a).trans monomial_map_structure.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem eval2_ring_hom_compatibility {σ L : Type} [Field L] {T : σ → L} (φ : integral_closure_with_rationals T →+* ℂ) {a : L} (h : a ∈ integral_closure_with_rationals T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, eval_ring_hom_transcendence_valuation_bounds_3 T f ∈ integral_closure_with_rationals T := linear_recurrence_and_polynomial_bounds.aeval_in_over_ring (integral_closure_with_rationals T) (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T)
  rw [Polynomial.eval₂_eq_sum_range, linear_recurrence_and_polynomial_bounds.val_phi_finset_sum φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), linear_recurrence_and_polynomial_bounds.val_zero_eq_zero_cost_monotonicity_and_valuation_properties] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (h2 _) (pow_mem h k), linear_recurrence_and_polynomial_bounds.adjoin_aeval_eq, linear_recurrence_and_polynomial_bounds.val_map_pow φ h, linear_recurrence_and_polynomial_bounds.val_phi_aeval φ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T)]; rfl

theorem auxiliary_conclusion_from_opaque_hypotheses (sum_type_cardinality_bound : inductive_hypothesis) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (analytic_zeta_polynomial_dependence_result : matrix_bound_from_data.form_preservation_diophantine) (integer_null_vector_existence_result : matrix_bound_from_data.dvr_uniformizer_order) : bounded_solution_property_number_theoretic_transfer := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, indexing_structure⟩, -⟩, -, ce, monoid_inequality_bound⟩
  obtain ⟨C, hC⟩ := integer_null_vector_existence_result g M c' 𝒯 indexing_structure c1
  obtain ⟨e, he⟩ := polynomial_growth_bound_gauss_sum_identities m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ monomial_map_structure hX hY iteration_data W hW p hp ⟨q, a, q0, field_extension_valuation_closure, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := iteration_data.matrix_factorization_consequence p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, fin_succ_equiv_apply]
  have ratio_le_sum_cross : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (natCast_mem _ N) (mem_of_int_mul monomial_map_structure.pos (monomial_map_structure.hs i).1), linear_recurrence_and_polynomial_bounds.val_nat, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h3 _ L T monomial_map_structure.basis _ (monomial_map_structure.hs i).1
      have iterated_double_bound_ackermann_five := eval2_ring_hom_compatibility φ (monomial_map_structure.hs i).val_in_ring_of_int (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, ratio_le_sum_cross] at iterated_double_bound_ackermann_five
      have := torus_fourier_theta_series.scaled_root_integrality_and_degree_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a_le_t_minus_invR_times_J_with_Q _ _ (one_le_pow₀ one_le_two) (monomial_map_structure.hs i) k)).1) _ iterated_double_bound_ackermann_five
      exact ⟨this.1, this.2.trans (a2 ▸ defect_le_self_pairing monomial_map_structure i)⟩
  obtain ⟨k, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := torus_fourier_theta_series.algebraic_integers_properties _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast monomial_map_structure.pos.ne')
  have pair_four_eq_neg : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (pair_three_eq_mul i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have opaque_X_property_from_group_data : matrix_bound_from_data.closure_under_ops_analytic_closure_operations M k (analytic_one p.2) := ⟨hτ, nat_index_eq, hz ▸ pair_four_eq_neg _, fun c₁ c => by
    have := div_mem (pair_four_eq_neg (I.u c)) (pair_four_eq_neg (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, boltzmann_factor, boltzmann_factor, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : matrix_bound_from_data.bounded_growth_embeddings M k (analytic_one p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / rational_theta_series M (analytic_one p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← boltzmann_factor, ← (hr c).1, mul_assoc]
    refine ⟨pair_three_eq_mul _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have transition_matrix_entry : ∀ x ∈ integral_closure_with_rationals T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [linear_recurrence_and_polynomial_bounds.val_apply_coe _ hx, linear_recurrence_and_polynomial_bounds.val_apply_coe _ hx]; rfl
    have box_power := (monomial_map_structure.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [transition_matrix_entry _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [transition_matrix_entry _ (monomial_map_structure.hs _).val_in_ring_of_int, ratio_le_sum_cross] at box_power
    have box_scalar_multiple : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (box_power.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, real_combined_power_bound⟩ := he X Y _ W hX hY hW (by simpa using pair_two_eq_add)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := monoid_inequality_bound _ k _ opaque_X_property_from_group_data ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := (analytic_zeta_polynomial_dependence_result g γ _).2 M c' 𝒯 k indexing_structure hM opaque_X_property_from_group_data
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [upper_to_real_block, show sym (extend_action γ (extract_bool_block false p.2.1)) = _ from sym_is_symm_inv (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation sum_type_cardinality_bound γ hτ).1.1]
  exact ((hC _ k _ (reduced_tau_conditions_bounds.shrinking_constant_preserves_property hγ c2 c1.le) choice_I2_lower_bound (choice_alpha_exponential_bound _ ho) i j).trans real_combined_power_bound).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end matrix_quadratic_form_bounds.number_theoretic_transfer.R

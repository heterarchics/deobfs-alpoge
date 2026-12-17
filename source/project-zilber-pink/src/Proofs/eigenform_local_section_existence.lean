import Proofs.norm_product_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S MvPolynomial
open automorphic_transfer_framework hiding separating_model_data
open matrix_quadratic_form_bounds (triplet_structure separating_model_data fin_g_coproduct symm_implies rational_theta_series filtration_pair all_valid_partitions_finset)
open theta_series_lie_algebra (co extended_siegel_domain at_5 delta_i coefficient_sum_type optional_ordered_pair)
open approximation_growth_bounds (E Le growth_param_conditions approximate_function le_one_of_le_enum le_R_implies_le_E)
open fast_growing_bounds_algebraic.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem main_result (lv : F.theta_abelian_variety_heights) (go : good_triples_height.main_prop_statement_good_triples_height) (matrix_map_subtype : bounded_evaluation_scheme) (sp : refinement_existence) (j_sigma_mul_epsilon_sigma : existence_of_special_jacobian) (mu : bounded_fiber_membership) : def_covering_existence := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R property_embedding_monotone_in_R cs p_lifts_to_ring q0 rat_matrix_to_real_matrix bal iterated_schwartz_lemma_alg_closed
  have G := (go g' M (iterated_schwartz_lemma_alg_closed.mono (by norm_num) le_add_self)).good
  have l := G.compatible_structure_canonical_family
  obtain ⟨h_block_diag_support, submatrix_2, -⟩ : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality B.D R := property_embedding_monotone_in_R.2.2.1.1
  replace h_block_diag_support : growth_param_conditions R := h_block_diag_support
  obtain ⟨R', h⟩ := exists_nat_ge ‖B.D.y₀‖
  have fiber_norm_scaling : witt_congruence_pair B.D (R + R') := ⟨h_block_diag_support.mono le_self_add, ⟨submatrix_2.1.trans le_self_add, fun i j k => (submatrix_2.2 i j k).trans (Int.ofNat_le.2 le_self_add)⟩,
    _, mem_connectedComponentIn B.D.mem, fun i => (norm_le_pi_norm _ i).trans (h.trans (Nat.cast_le.2 le_add_self))⟩
  obtain ⟨_, -, hc⟩ := matrix_map_subtype B.D g' m c _ fiber_norm_scaling ⟨cs.1.trans le_self_add, cs.2.1.trans le_self_add,
    fun _ _ _ => bounded_monotone_monotonicity_growth_bounds (cs.2.2.1 _ _ _) le_self_add, fun _ _ _ => bounded_monotone_monotonicity_growth_bounds (cs.2.2.2 _ _ _) le_self_add⟩ q τ q0 bal p_lifts_to_ring
  obtain ⟨y, u, tr, -⟩ := sp _ _ fiber_norm_scaling
  obtain ⟨𝒥, coefficient_true_branch⟩ := j_sigma_mul_epsilon_sigma _ _ _ _ _ _ y u hc tr
  have ms := fun y u => (p_lifts_to_ring y u).1.1
  obtain ⟨C, C0, hC⟩ := jacobian_norm_determinant_identity_monotonicity_growth_bounds coefficient_true_branch ms
  have bound_iterated := factorial_bound_le (cs.1.trans (le_self_add : R ≤ R + M)) le_add_self
  have graded_alg_hom_iterated := (mu g' M _ l).1
  have M0 := iterated_schwartz_lemma_alg_closed.1
  have index_three : 0 < 8 * M ^ 2 * (Fintype.card (separating_model_data g' M)).factorial := by positivity
  have prime_bound : Even (8 * M ^ 2 * (Fintype.card (separating_model_data g' M)).factorial) := ((show Even 8 from ⟨4, rfl⟩).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (separating_model_data g' M)).factorial = b at bound_iterated graded_alg_hom_iterated index_three prime_bound
  replace h_block_diag_support := h_block_diag_support.mono (le_self_add : R ≤ R + M)
  have k : ∀ y ∈ B.D.X, ‖𝒥 y ^ b‖ ^ 2 * matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up B.D y ^ (2 * q * b) = (C * ((τ y).map im).det) ^ b := fun y u => by
    rw [norm_pow, pow_right_comm, pow_mul, ← mul_pow, (hC y u).2]
  refine ⟨2 * b, le_one_of_le_enum h_block_diag_support (.mul .rational_num_bound bound_iterated.mono), 2 * q * b, le_one_of_le_enum h_block_diag_support (.mul (.mul .rational_num_bound (.le_of_le_R (rat_matrix_to_real_matrix.trans le_self_add))) bound_iterated.mono),
    fun y => 𝒥 y ^ b, ⟨⟨by positivity, by positivity, (good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies _).pow_mem coefficient_true_branch.jet_implies.1 b, fun i => lift_to_D_map coefficient_true_branch ms (u := (rational_theta_series M · i)) (G.base.jet_implies i)⟩,
      ?_, ?_, fun y₁ u₁ => ?_⟩, ms⟩
  · rintro δ ⟨δ', v, t⟩
    refine ⟨good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv t.1, fun y u => ?_⟩
    obtain ⟨s, -, hs⟩ := ((matrix_quadratic_form_bounds.index_type_option_holds _ M _ l).1 δ').1 v _ (ms y u)
    exact ⟨s, (congrArg (rational_theta_series M) (t.2 y u)).trans hs, eigenvalue_jacobian_power_identity coefficient_true_branch ms l (iterated_schwartz_lemma_alg_closed.relation_energy_divides_M (by norm_num) (le_R_implies_le_E 9 (by omega))) prime_bound graded_alg_hom_iterated v t u hs⟩
  · obtain ⟨C₁, _, _, _, -, -, -, -, s⟩ := sequence_selector_def l
    refine ⟨(C₁ / C) ^ b, fun y u => (one_le_pow₀ (n := b) (s _ (ms y u)).1).trans_eq ?_⟩
    rw [k y u, show 2 * (2 * b) = 4 * b by ring, pow_mul, ← mul_pow, ← mul_pow, mul_left_comm _ C, ← mul_assoc (C₁ / C),
      div_mul_cancel₀ _ C0.ne']
  · obtain ⟨U, hU, u⟩ := G.base.Z_F_family _ (ms _ u₁)
    refine ⟨_, le_one_of_le_enum h_block_diag_support (.pow .rational_num_bound (.le_of_le_R (cs.1.trans le_self_add))), _, automorphic_forms.automorphic_form_factorization.product_polynomial_homogeneous l hU, by simpa only [map_prod, eval_X] using u,
      fun j => (uniform_bound_product_norm l hU j).elim fun K hK => ⟨(C ^ (4 ^ g' + j) * K) ^ b, fun y u => ?_⟩⟩
    have := (ms y u).2.det_pos
    rw [k y u, ← mul_assoc 2, pow_mul, pow_right_comm (C * _), ← mul_pow, mul_pow C, mul_left_comm]
    simp only [map_prod, eval_X]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (ms y u)) (by positivity)) b

end diophantine_approximation_bounds_7.direct_sum_decomposition

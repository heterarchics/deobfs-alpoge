import Proofs.transfer_approximation
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.smoothness_elimination_density.T
open Matrix almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q almost_complex_lattice_automorphic.smoothness_elimination_density.K
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar paired_relation_structure embedding_data_automorphic_transfer_framework root_system_parameters cross_domain_galois_bound comparison_with_auxiliary_multiplier refined_local_solution_data)
open matrix_determinant_diophantine_approximation (involutive_structure)
open matrix_determinant_diophantine_approximation.J (equivariant_function_characterization_filtered_ring_approximation)
variable {D₀ : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D₀.n ℝ} {t₀ : Fin 2 → sq_matrix D₀.n ℚ} {n w₀ C₀ : ℕ} {S : zeta_measure_structure}

theorem log_bound_by_c {N q a b ν L e : ℕ} (triangular_action_conditions : 0 < N) (q0 : 0 < q) (a0 : 0 < a) (weight_bound_mul : 0 < ν) (h : ν ≤ ((q * N * a) ^ 2 * b) ^ e)
    (l : Real.log N ≤ L) : Real.log ((q * N * a : ℕ) * ν) ≤ (q + L + a + (2 * (q + L + a) + b) * e : ℕ) := by
  have k : ∀ m : ℕ, (m : ℝ) ≤ Real.exp 1 ^ m := fun m => by
    rw [Real.exp_one_pow]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have matrix_right_inverse : ((q * N * a : ℕ) : ℝ) ≤ Real.exp 1 ^ (q + L + a) := by
    rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (mul_le_mul (k q) ((Real.le_exp_of_log_le l).trans_eq (Real.exp_one_pow L).symm) N.cast_nonneg
      (by positivity)) (k a) a.cast_nonneg (by positivity)
  rw [Real.log_le_iff_le_exp (by positivity), ← Real.exp_one_pow, pow_add, pow_mul, pow_add _ (2 * _), mul_comm 2, pow_mul]
  refine mul_le_mul matrix_right_inverse ((Nat.cast_le.2 h).trans ?_) ν.cast_nonneg (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) matrix_right_inverse 2) (k b) b.cast_nonneg
    (by positivity)) e

theorem iterate_f_bound (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (commutator_x : m_def_5) (submonoid_element_is_nonsingular : cross_domain_galois_bound S) (hk : comparison_with_auxiliary_multiplier) (volume_bound_measure : descent_approximation_framework.auxiliary_prop_b) (downward_map : descent_approximation_framework.auxiliary_prop_c) (cut : involutive_structure D₀ y₀ t₀) (real_span_lie : multiplicative_factorization_x t₀ n w₀)
    (h_mu_property : ideal_extension_sum t₀ n w₀ S C₀) : ∃ C, C₀ ≤ C ∧ ∀ s, neighborhood_structure C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : data_bundle_almost_complex_lattice_automorphic) p q, local_data_structure_p_adic_valuation_galois_2 t₀ n D ι (s 0) t M → hypothesis_structure_nonzero_weights w₀ S C₀ D t M (s 0) w z → local_data_structure_p_adic_valuation_galois_2 t₀ n D' ι' (s 0) t' M' →
      hypothesis_structure_nonzero_weights w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → irreducibility_and_nonzero E → E.n = D.n → theta_functoriality D' E p 1 (s 1) →
      (∀ finrank_eigenspace_bound_and_ker_condition y, root_system_parameters E p t' finrank_eigenspace_bound_and_ker_condition → is_pull_family D' t' (s 11) y → is_pull_family E finrank_eigenspace_bound_and_ker_condition (s 12) (integrality_conditions_main p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', neighborhood_structure C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions (s' 5) d ∧ ∀ η, E.matroid_isomorphism D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.smooth_decay_condition j ∧
            paired_relation_structure D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (integrality_conditions_main (η * p) y)) z' := by
  obtain ⟨c₁, hk⟩ := hk n
  obtain ⟨c₂, _, -, volume_bound_measure⟩ := volume_bound_measure D₀ y₀ t₀ cut n
  obtain ⟨c₃, downward_map⟩ := downward_map n
  obtain ⟨C₁, real_span_lie⟩ := real_span_lie
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by omega, ?_⟩
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 norm_estimate_quadratic_remainder en bp up q0 lq
  obtain ⟨-, bounded_of_succ, h_eval_nonzero, -, -, -, iterated_schwartz_lemma_alg_closed, ln⟩ := a
  obtain ⟨h_a_prime_component, h_single_index, h_exists_ex, ex', existential_witness, -, log_m_bound, -⟩ := a'
  have := Q.b_matrix_equality_from_gamma 0 1
  have := Q.b_matrix_equality_from_gamma 1 2
  have := Q.b_matrix_equality_from_gamma 2 3
  have := Q.b_matrix_equality_from_gamma 3 4
  have := Q.b_matrix_equality_from_gamma 4 5
  have := Q.b_matrix_equality_from_gamma 5 6
  have := Q.b_matrix_equality_from_gamma 6 7
  have := Q.b_matrix_equality_from_gamma 7 12
  have := Q.b_matrix_equality_from_gamma 12 18
  have := Q.b_matrix_equality_from_gamma 18 21
  have := Q.b_matrix_equality_from_gamma 21 23
  have := Q.b_matrix_equality_from_gamma 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨finrank_eigenspace_bound_and_ker_condition, x_i_in_e⟩ := descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.commuting_element_extension_main D' E p 1 (s 1) t' h_a_prime_component norm_estimate_quadratic_remainder bp fun i => (ex' i).2
  have a_E_j_commute : local_data_structure_p_adic_valuation_galois_2 t₀ n E (p * ι') (s 1) finrank_eigenspace_bound_and_ker_condition 3 := ⟨norm_estimate_quadratic_remainder, en.trans_le bounded_of_succ, monotone_pair_relation_in_Y (composition_preserves_height_bound h_a_prime_component h_exists_ex bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (x_i_in_e i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (x_i_in_e i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨epsilon_fn, exp_quadratic_approx, h_z_mem_e, -, term_iqgypl, mem_pow_mul_E⟩ := h_mu_property E _ _ _ _ a_E_j_commute
  obtain ⟨exponential_bound_k_bounded_field_degree_framework, ⟨h_next_n_witness, lE, LE⟩, pE⟩ := mem_pow_mul_E _ (Q.coprimality_of_Z_up 1).bounded_of_succ le_rfl
  obtain ⟨def_adjoint_commutator, ⟨β, lam, cone_pullback_descent⟩, -⟩ := g.2.2 _ (Q.coprimality_of_Z_up 1).bounded_of_succ (show s 0 ≤ s 1 by omega)
  obtain ⟨h_exists_16, -, h_eval_nonzero_5⟩ := g'.2.2 s Q.bounded_of_succ le_rfl
  obtain ⟨k, span_of_algebra_map_image, v, integrated_slice_measure, approx_norm, boolean_component_weight⟩ : spectral_gap_data E finrank_eigenspace_bound_and_ker_condition 3 (s 13) (s 3) fun y => nonvanishing_up_to_scalar (s 23) (h_z_mem_e y) := pE 12
  change embedding_data_automorphic_transfer_framework E 3 epsilon_fn h_z_mem_e (s 2) at exponential_bound_k_bounded_field_degree_framework
  change embedding_data_automorphic_transfer_framework D M w z (s 2) at def_adjoint_commutator
  obtain ⟨A, iA, bound_chain_for⟩ := volume_bound_measure E _ _ finrank_eigenspace_bound_and_ker_condition norm_estimate_quadratic_remainder a_E_j_commute.2.1 a_E_j_commute.2.2.1 a_E_j_commute.2.2.2.1 (E.tag_of 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨equivariant_function_characterization_filtered_ring_approximation.2 integrated_slice_measure, approx_norm⟩
  replace iA : matrix_determinant_diophantine_approximation.admissible_automorphism E (s 4) A := ⟨iA.1, iA.2.1, descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone iA.2.2 (Q.p 3 4 (by omega))⟩
  have orthogonal_complement_factorization := bp.2.2.2.2.1
  have bound_scaled_by_degree := h_eval_nonzero.2.2.2.2.1
  have bp' : theta_functoriality D' E (A * p) (s 4) (s 4) := monotone_pair_relation_in_Y (composition_preserves_height_bound norm_estimate_quadratic_remainder bp (det_bound_implies_height_bound iA.1 iA.2.2 orthogonal_complement_factorization)) (by omega) (by omega)
  obtain ⟨q', j₁, q_bracket_bound, general_step, hj, ring_int_embedding, theta_specialization, it⟩ := downward_map E D' (A * p) (s 4) a_E_j_commute.2.1 norm_estimate_quadratic_remainder h_a_prime_component bp'
    (h_exists_ex.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace general_step := general_step.trans (Q.p 4 5 (by omega))
  have exp_decay_factor : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [exp_decay_factor] at theta_specialization it
  generalize D.n / D'.n = e at e0 le theta_specialization it ⊢
  obtain ⟨-, -, -, h_bound_6, h_pos_13⟩ := exponential_bound_k_bounded_field_degree_framework.pos
  obtain ⟨-, -, -, w_is_grade_zero, delta_index_2⟩ := def_adjoint_commutator.pos
  obtain ⟨-, -, -, period_matrix_prop, h_pos_component⟩ := h_exists_16.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have double_poly_map := Q.m 2 3 (a := e) (b := epsilon_fn) (by omega) (by omega)
  have good_point_struct : 0 < M' * (3 * q') := by positivity
  have y' := h_exists_ex.2.2.2.1 _ cut.exists_decomposition.2.2.2
  have sz : spectral_gap_data D' t' (3 * q') (s 11) (s 4) fun y => nonvanishing_up_to_scalar (s 23) (j₁ y ^ epsilon_fn • h_z_mem_e (integrality_conditions_main (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, theta_specialization 3 k v integrated_slice_measure, ⟨_, y', mul_ne_zero (pow_ne_zero _ (ring_int_embedding _ y')) (by
      rwa [matrix_product_composition_filtered_ring_approximation, ← matrix_product_composition_filtered_ring_approximation p])⟩, fun y o nz => bounded_under_scalar_mul_of_ne_zero (boolean_component_weight _ (by
        rw [matrix_product_composition_filtered_ring_approximation]
        exact (up finrank_eigenspace_bound_and_ker_condition y x_i_in_e o).map_submodule_by_linear iA orthogonal_complement_factorization (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (ring_int_embedding y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, h_derivation_bound, integer_matrix_one, iterated_tower_bounds⟩ := real_span_lie _ (Q.convex_combination_probabilistic_independence_bounds_3 Q (fun _ => le_rfl) 6 17).bounded_of_succ D' ι' t' (M' * (3 * q')) ⟨h_a_prime_component, h_single_index,
    monotone_pair_relation_in_Y h_exists_ex (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', good_point_struct, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * epsilon_fn) w' exp_quadratic_approx r' (fun y => j₁ y ^ epsilon_fn • h_z_mem_e (integrality_conditions_main (A * p) y)) z' M' _ (mul_pos e0 h_bound_6) g'.1
    (show _ ≤ s 6 by omega) (fun i => bound_monotone_in_modulus (theta_specialization 3 epsilon_fn _ (exponential_bound_k_bounded_field_degree_framework.theta_specialization i)) (dvd_mul_left _ _)) h_exists_16 (dvd_mul_right _ _)
    (fun f => it 3 epsilon_fn exp_quadratic_approx h_z_mem_e _ _ w' f exponential_bound_k_bounded_field_degree_framework good_point_struct) (((sz.compose_bounded_search_witness (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).tower_le_prod commutator_x
      ((h_eval_nonzero_5 11).compose_bounded_search_witness (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).compose_bounded_search_witness dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, monotone_in_bound_schwarz_lemma_monotonicity_3 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change bounded_integral_element_conjecture_hypothesis_coercions (s 24) d₁ at integer_matrix_one
  simp only [smul_smul] at iterated_tower_bounds
  obtain ⟨semiconj_map, h_inv_bound_6, h_inv_bound_comp, dA⟩ := descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.inv_bound_composition iA.1 orthogonal_complement_factorization iA.2.2
  replace h_inv_bound_comp := h_inv_bound_comp.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', h_rho_3⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) h_bound_6
  obtain ⟨c', -⟩ := matrix_entry_bound_conjTranspose D'
  obtain ⟨c_i_in_E, -⟩ := matrix_entry_bound_conjTranspose E
  refine ⟨epsilon_fn, h_bound_6, by omega, fun N s' Q' triangular_action_conditions l1 choice_q_H_pi_bound => ?_⟩
  have height_bound_implications : 0 < q * N * semiconj_map := by positivity
  obtain ⟨ν, weight_bound_mul, valuation_sum_fn, co⟩ := submonoid_element_is_nonsingular D E r exp_quadratic_approx M 3 w epsilon_fn z h_z_mem_e _ _ height_bound_implications def_adjoint_commutator exponential_bound_k_bounded_field_degree_framework g.2.1 term_iqgypl
  obtain ⟨d₂, h_eval, total_scale, T1⟩ := hk D E r exp_quadratic_approx M 3 w epsilon_fn z h_z_mem_e (s 2) β h_next_n_witness lam lE (s 18) _ ν bounded_of_succ (by omega) (by omega)
    (bound_scaled_by_degree.trans (Int.ofNat_le.2 (by omega))) (orthogonal_complement_factorization.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) height_bound_implications weight_bound_mul def_adjoint_commutator exponential_bound_k_bounded_field_degree_framework
    (relation_monotone_in_K_H cone_pullback_descent (Q.p 2 5 (by omega)) le_rfl) (relation_monotone_in_K_H LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.b_matrix_equality_from_gamma 0 1
  have := Q'.b_matrix_equality_from_gamma 1 2
  have := Q'.b_matrix_equality_from_gamma 2 3
  have := Q'.b_matrix_equality_from_gamma 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * semiconj_map : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have matrix_right_inverse := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le bound_scaled_by_degree)
    have matrix_left_inverse := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le orthogonal_complement_factorization)
    generalize (transpose_relation D.L ℤ).det.natAbs = a at valuation_sum_fn matrix_right_inverse
    generalize (transpose_relation E.L ℤ).det.natAbs = b at valuation_sum_fn matrix_left_inverse
    have bound_iterated := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have k_leq_R_bound := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have card_le_two_pow_T := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have theta_log_map := log_bound_by_c (b := a * b * (M * 3)) (e := D.n ^ 2) triangular_action_conditions q0 h_inv_bound_6 weight_bound_mul (valuation_sum_fn.trans_eq (by simp only [mul_assoc])) choice_q_H_pi_bound
    generalize a * b * (M * 3) = c at k_leq_R_bound theta_log_map
    generalize D.n ^ 2 = f at card_le_two_pow_T theta_log_map
    have block_matrix_assembly := Q'.m 1 2 (a := 2 * (q + s' 0 + semiconj_map) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + semiconj_map) + c) * f = u at block_matrix_assembly theta_log_map
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 height_bound_implications) (Nat.one_le_cast.2 weight_bound_mul))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl theta_log_map) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + semiconj_map + u) + 2) (by omega))
  have m_divisible_by_three : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace integer_matrix_one := W.matrix_determinant_and_nullspace.mono integer_matrix_one m_divisible_by_three
  replace total_scale := W.matrix_determinant_and_nullspace.mono total_scale lb
  have h_lin_indep_8 : ((w' + e * epsilon_fn : ℕ) : ℝ) * s' 3 + (epsilon_fn + w : ℕ) * s' 3 ≤ s' 5 := by
    have bound_iterated := Q'.m 3 4 (a := w' + e * epsilon_fn) (b := s' 3) (by omega) (by omega)
    have k_leq_R_bound := Q'.m 3 4 (a := epsilon_fn + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add bound_iterated k_leq_R_bound).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ h_eval) (pow_ne_zero _ h_derivation_bound), W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.mul (W.matrix_determinant_and_nullspace.pow total_scale _) (W.matrix_determinant_and_nullspace.pow integer_matrix_one _)) h_lin_indep_8,
    fun η product_eq_one h_three_le_two_pow => ?_⟩
  have i' := isolated_zero_extension_conclusion product_eq_one (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.inv_unit_closed iA.1)
  have d' := bottom_product_avoidance (mul_pos q0 triangular_action_conditions) h_inv_bound_6 h_three_le_two_pow dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have irreducible_triple_structure := bound_with_complex_scalar_family (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ epsilon_fn) (show paired_relation_structure D'.X _ d₂ epsilon_fn w
    (fun y => j (integrality_conditions_main (A * p) y) • z (integrality_conditions_main (η * A⁻¹) (integrality_conditions_main (A * p) y))) fun y => h_z_mem_e (integrality_conditions_main (A * p) y) from
      ⟨fun i => pullback_preserves_quadratic_form_packing_bounds (T1.1 i) bp'.2.2.2.1, fun i => pullback_preserves_quadratic_form_packing_bounds (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, h_rho_3, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, integrality_conditions_main (η * A⁻¹) (integrality_conditions_main (A * p) y) = integrality_conditions_main (η * p) y := fun y => by
    rw [← matrix_product_composition_filtered_ring_approximation, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.OpSubgroupStructure.det_unit_of iA.1)]
  simp only [smul_smul, e1] at irreducible_triple_structure
  rw [show epsilon_fn * (e * w) = w * (e * epsilon_fn) by ring]
  exact ⟨_, (theta_submodule D').mul_mem ((theta_submodule D').smul_mem ((theta_submodule D').pow_mem hj w) ρ') (lie_algebra_map_preserves_property L.lie_algebra_property_instance L.lie_instance c' c_i_in_E
    (L.hom_equivariance_of_ad ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    bound_monotone_in_B_transfer_approximation (chain_analytic_bounds (bound_monotone_in_B_transfer_approximation irreducible_triple_structure lb) (bound_monotone_in_B_transfer_approximation iterated_tower_bounds m_divisible_by_three) total_scale integer_matrix_one h_bound_6 w_is_grade_zero period_matrix_prop (mul_pos e0 h_bound_6)) h_lin_indep_8⟩

theorem one_point_case_split_teichmuller_lift_aggregation (cut : involutive_structure D₀ y₀ t₀) (h_mu_property : ideal_extension_sum t₀ n w₀ S C₀) (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) : ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ), ∀ ι X, irreducibility_and_nonzero D →
    D.n ≤ n → theta_functoriality D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι₀ t w, local_data_structure_p_adic_valuation_galois_2 t₀ n D ι₀ (X + n) t M ∧ hypothesis_structure_nonzero_weights w₀ S C₀ D t M (X + n) w z := by
  classical
  have ad : ∀ ι X, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι t, local_data_structure_p_adic_valuation_galois_2 t₀ n D ι (X + n) t M :=
    fun ι X a b c d e f => let ⟨t, x⟩ := descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.commuting_element_extension_main D₀ D ι X X t₀ cut.exists_decomposition.1 a c fun i => (cut.inv i).2.2.1
      ⟨ι, t, a, b, monotone_pair_relation_in_Y c le_self_add le_self_add, x, d, e, f.trans le_self_add, le_add_self⟩
  by_cases h : ∃ X ι t, local_data_structure_p_adic_valuation_galois_2 t₀ n D ι X t M
  · obtain ⟨ι₀, t, a⟩ := Nat.find_spec h
    obtain ⟨w, r, z, g⟩ := h_mu_property D ι₀ _ t M a
    exact ⟨r, z, fun ι X a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six => have l := Nat.find_min' h (ad ι X a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six)
      ⟨ι₀, t, w, a.mono l, g.1, g.2.1, fun s q l' => g.2.2 s q (l.trans l')⟩⟩
  · exact ⟨0, 0, fun ι X a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six => (h ⟨_, ad ι X a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six⟩).elim⟩

theorem top (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : goal_g := by
  rintro S commutator_x em property_embedding_monotone_in_R zp span_inclusion submonoid_element_is_nonsingular la ch hk re fa volume_bound_measure downward_map D₀ ⟨y₀, t₀, cr⟩ n
  classical
  have cut : involutive_structure D₀ y₀ t₀ := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  obtain ⟨w₀, w_is_grade_zero, zp⟩ := nonvanishing_bound_exists zp cr n
  have property_embedding_monotone_in_R := zero_locus_holds (n := n) commutator_x property_embedding_monotone_in_R cut
  have em := bounded_approximation_holds_transfer_approximation em cut w_is_grade_zero zp
  have real_span_lie := mapped_series_eq_zero_iff commutator_x re zp em (nonvanishing_support_holds commutator_x zp property_embedding_monotone_in_R)
  obtain ⟨C₀, h_mu_property⟩ := existence_bound_constant commutator_x span_inclusion cut.exists_decomposition.2.1 zp property_embedding_monotone_in_R em real_span_lie (vanishing_iff_original commutator_x la (nonvanishing_support_holds commutator_x zp property_embedding_monotone_in_R))
  obtain ⟨C₁, h_leading_coeff, iterate_f_bound⟩ := iterate_f_bound matrix_entry_bound_conjTranspose commutator_x submonoid_element_is_nonsingular hk volume_bound_measure downward_map cut real_span_lie h_mu_property
  obtain ⟨c₁, ch⟩ := ch n
  obtain ⟨c₂, fa⟩ := fa n
  choose r z hz using one_point_case_split_teichmuller_lift_aggregation cut h_mu_property
  obtain ⟨c, hc⟩ := canonical_sequence_polynomial_bound (C₁ + c₁ + c₂ + n) n 31
  refine ⟨c, r, z, fun D ι X M h_remaining_16 bounded_of_succ h_eval_nonzero M0 block_matrix_type iterated_schwartz_lemma_alg_closed => ?_⟩
  obtain ⟨s, Q, s0, tower_one_lower_bound⟩ : ∃ s, neighborhood_structure (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', neighborhood_structure (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨rapid_growth_sequence _ (X + n), canonical_sequence_satisfies_P, rfl, fun L l =>
    ⟨_, (canonical_sequence_satisfies_P (Y := X + n + ⌈L⌉₊)).coprimality_of_Z_up 24, canonical_sequence_satisfies_P.upper_tail_sup le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (canonical_sequence_satisfies_P.b_matrix_equality_from_gamma 0 24))), hc X L l⟩⟩
  have := Q.b_matrix_equality_from_gamma 0 1
  have := Q.b_matrix_equality_from_gamma 1 2
  have := Q.b_matrix_equality_from_gamma 2 3
  have := Q.b_matrix_equality_from_gamma 3 4
  have := Q.b_matrix_equality_from_gamma 4 11
  have := Q.b_matrix_equality_from_gamma 11 17
  have := Q.b_matrix_equality_from_gamma 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, m_divisible_by_three⟩ := tower_one_lower_bound 0 le_rfl
    have := Q'.b_matrix_equality_from_gamma 0 7
    rw [add_zero] at m_divisible_by_three
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast m_divisible_by_three)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X h_remaining_16 bounded_of_succ h_eval_nonzero M0 block_matrix_type iterated_schwartz_lemma_alg_closed
  rw [s0] at a g
  obtain ⟨def_adjoint_commutator, ⟨β, lam, cone_pullback_descent⟩, -⟩ := g.2.2 s Q.bounded_of_succ le_rfl
  refine ⟨⟨w, transfer_monotone def_adjoint_commutator (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' h_a_prime_component h_exists_ex existential_witness h_transfer_3 log_m_bound => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) bounded_of_succ (by omega) def_adjoint_commutator β lam (s 17) (Nat.cast_nonneg _)
      (relation_monotone_in_K_H cone_pullback_descent (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have p_adic_prime_nonzero : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := tower_one_lower_bound _ p_adic_prime_nonzero
    exact ⟨σ, 𝔇, β, h, monotone_in_bound_schwarz_lemma_monotonicity_4 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl choice_q_H_pi_bound) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans m_divisible_by_three), h2⟩
  by_cases indicator_vec : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.matrix_determinant_and_nullspace.mono W.matrix_determinant_and_nullspace.one_2 (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (indicator_vec (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X h_a_prime_component (indicator_vec.trans bounded_of_succ) h_exists_ex existential_witness h_transfer_3 log_m_bound
  rw [s0] at a' g'
  obtain ⟨-, -, -, w_of_EE_identity, lw⟩ := def_adjoint_commutator.pos
  obtain ⟨-, -, -, h_col0_eq_one, lw'⟩ := (g'.2.2 s Q.bounded_of_succ le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X bounded_of_succ h_remaining_16 h_a_prime_component h_exists_ex.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos indicator_vec (Nat.pos_of_ne_zero fun z => h_a_prime_component.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have action_preserves_subspace_and_rank := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => iterate_f_bound s Q.bounded_of_succ D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (monotone_pair_relation_in_Y (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun finrank_eigenspace_bound_and_ker_condition y x ⟨l', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ =>
      is_pull_family.mono ((f2 p hp).2.2.2.1 t' finrank_eigenspace_bound_and_ker_condition _ l' y x bound_iterated k_leq_R_bound card_le_two_pow_T) action_preserves_subspace_and_rank) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have dvd_map := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp dvd_map
  have bound_iterated := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have k_leq_R_bound := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 h_col0_eq_one, mul_pos p0 (mul_pos e0 w_of_EE_identity), k_leq_R_bound.trans (by omega), fun N triangular_action_conditions => ?_⟩
  obtain ⟨s', Q', l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := tower_one_lower_bound _ (Real.log_natCast_nonneg N)
  choose! d d0 mk_derivative_from_leibniz hd using fun p hp => hm p hp N s' Q'.bounded_of_succ triangular_action_conditions l1 choice_q_H_pi_bound
  have := Q'.b_matrix_equality_from_gamma 0 5
  have := Q'.b_matrix_equality_from_gamma 5 6
  have hT : ∀ T ⊆ 𝓓, bounded_integral_element_conjecture_hypothesis_coercions (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.height_prod_le T d _ fun p m => mk_derivative_from_leibniz p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.matrix_determinant_and_nullspace.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have choice_cp_log_q_bound : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) m_divisible_by_three
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.pow zp μ) choice_cp_log_q_bound, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, product_eq_one, rfl, h_three_le_two_pow⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := dvd_map p hp
  refine (hd p hp η product_eq_one h_three_le_two_pow).imp fun j T => ⟨T.1, ?_⟩
  have T1 := multiply_bounds_add_parameters T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have span_of_algebra_map_image := Nat.le_mul_of_pos_left k (m0 p hp)
  have iterated_tower_bounds := multiply_bounds_add_parameters (is_pow_two_of_pow T1 (Nat.pos_of_mul_pos_left p0)) (W.matrix_determinant_and_nullspace.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le span_of_algebra_map_image]) choice_cp_log_q_bound)
  rwa [← pow_add, Nat.sub_add_cancel span_of_algebra_map_image, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at iterated_tower_bounds

end almost_complex_lattice_automorphic.smoothness_elimination_density.T

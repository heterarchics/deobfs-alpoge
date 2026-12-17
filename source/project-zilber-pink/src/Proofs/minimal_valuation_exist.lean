import Proofs.unit_inverse_congruence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module Filter NumberField
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open A (ball_norm_equivalence contraction_matrix_vector_bound unit_iff_two_sided_inverse_norm_one lift_matrix_invariance mem_ad_stabilizer_iff mem_proj_second_iff norm_sub_le_max norm_add_le_of_norm_le)
open B (fixing_subgroup_membership product_sum_eval)
variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 V : nat_le_mul_class D.n} {N d : ℕ} {z : vec_2 D.n ℤ} {f : Polynomial ℤ}

theorem gcd_in_span_bound (is_evaluation_lift_propagation : arc_relation_property → bounded_conjugate_existence) (galois_discriminant_cond : galois_discriminant_condition) (directional_derivative_via_chart_jacobian_chart_auxiliary : local_root_existence_valuation_integrality_spectral) (twisted_coeval_term : gaussian_lipschitz_bound) (integrated_counting_function : galois_transfer_property) (wf : problem_valid) (span_of_algebra_map_image : existence_of_l_adic_element) (combined_gauge_map : adjoin_closure_property) (st : refinement_existence) (ta : bounded_growth_subalgebra) (kernel_rank_uniqueness_from_axioms : kernel_rank_uniqueness)
    (sl : step_2_commutator_property) (submodule_image_existence_holds : submodule_image_existence) (combine_tori : weight_decomposition_proximity.subfield_integral_element) (S : zeta_measure_structure) : hypothesis_implies_f S := by
  intro ch ty jet_universe_contains_special_set f₀ D
  obtain ⟨c₁, ch⟩ := is_evaluation_lift_propagation ch
  obtain ⟨c₂, jet_universe_contains_special_set⟩ := jet_universe_contains_special_set D
  obtain ⟨c₃, tr⟩ := tor ta D
  obtain ⟨c₄, wf⟩ := wf D.n
  obtain ⟨h_witness_32, combine_tori⟩ := combine_tori ((D.n + 1) ^ (D.n + 1))
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * h_witness_32 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h triple_y_one_one_y_inv => ?_⟩
  have over_morphism_component_properties := (ty D U y G.energy_minus_max_def.1).1
  obtain ⟨s1, -, cancellation_mod_three⟩ := st D U y G.energy_minus_max_def.1.1
  obtain ⟨submatrix_2, -, cm, -⟩ := cancellation_mod_three e F
  obtain ⟨le, B', z, f, d, b', T⟩ := tr h
  obtain ⟨-, action_preserves_C, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.energy_minus_max_def.1.1 F T le
  obtain ⟨fd, fr, scaling_factor_existence, st'⟩ := pair_action_identity T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := product_sum_eval F₁
  have vec_val_fin_to_nat_valued := combine_tori F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.to_mvpolynomial.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.to_mvpolynomial.2.2.2.2 _ (scaling_factor_existence σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, fourier_transform_sum_b_identity, tuple_x, jet_universe_contains_special_set⟩ := jet_universe_contains_special_set k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  obtain ⟨h_coefficient_gap, nb, bounded_of_succ⟩ := G.energy_minus_max_def.2
  obtain ⟨⟨Ω, gamma_bound_to_self_bound, one_le_I_one, block_to_move_alt⟩, -⟩ := wf D.L e _ (M_nonsingular D.mem) submatrix_2 action_preserves_C
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * h_coefficient_gap := ⟨_, rfl⟩
  have two_pow_le_ack_three := h.1
  have height_zero_real : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.gcd_in_span_bound.1; have := bounded_of_succ.1; rw [hr]; positivity
  have kappa_injective := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => triple_y_one_one_y_inv _ (one_le_I_one ω.2)
  choose l u _ l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound using fun ω : Ω => ch (bounded_chart_structure F₁ ⊓ bounded_chart_structure K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (valuation_integrality_spectral.B.decomposition_group_antitone le_sup_left) (valuation_integrality_spectral.B.decomposition_group_antitone le_sup_right)⟩ (fun ρ m => ⟨fixing_subgroup_membership.2 fun a i => (congrArg (τ ω)
      (fixing_subgroup_membership.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (bounded_chart_structure K).mul_mem ((bounded_chart_structure K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(galois_discriminant_cond F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (galois_discriminant_cond K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have dvd_map : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' hecke_witness δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := tr h'
    obtain ⟨-, ca', -, exp_decay_factor, -⟩ := sl D U y e hecke_witness _ z' f' d' G.energy_minus_max_def.1.1 F T' le'
    have lv := compatible_structure_from_base v.hp.1 two_pow_le_ack_three fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have step_function_half := compatible_structure_from_base v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin integrated_counting_function (a := map_ofReal_formula (map_int_to_rat (w (3 * N)).1)) (a' := (map_ofReal_formula (map_int_to_rat (w' (3 * N)).1))⁻¹) submatrix_2 action_preserves_C block_to_move_alt fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := product_sum_eval (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', col_dot_symm, component_x⟩, -⟩ := directional_derivative_via_chart_jacobian_chart_auxiliary _ (u ω) (F₁ ⊔ K)
    have tau_sigma_membership : ∀ {A : vector_field_and_frame_conditions}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ bounded_chart_structure A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (component_x a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (fixing_subgroup_membership.1 j a m))
    exact approximate_function twisted_coeval_term span_of_algebra_map_image combined_gauge_map st kernel_rank_uniqueness_from_axioms submodule_image_existence_holds R G over_morphism_component_properties F s s' h h' T T' action_preserves_C ca' exp_decay_factor bounded_of_succ (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (dvd_map ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (dvd_map ω) cn
      (fun W => jet_universe_contains_special_set _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (choice_q_H_pi_bound ω)) lv step_function_half col_dot_symm
      (fixing_subgroup_membership.2 fun a m => (tau_sigma_membership le_sup_right (m_divisible_by_three ω).2 a m).trans (fixing_subgroup_membership.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => tau_sigma_membership le_sup_left (m_divisible_by_three ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have p_adic_prime_nonzero : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have h_one_le_l_2 := Real.log_nonneg q0
    have index_three : (0 : ℝ) ≤ B := B.cast_nonneg
    have one_le_y_x : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (vec_val_fin_to_nat_valued.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.gcd_in_span_bound.2.1.trans ‹_›)) (fourier_transform_sum_b_identity.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have h_zero_set_cover := Real.log_le_log (Nat.cast_pos.2 height_zero_real) (Nat.cast_le.2 y2)
    have def_delta_weighted_term := Real.log_le_log (by positivity) (Nat.cast_le.2 (tuple_x.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at h_zero_set_cover def_delta_weighted_term
    have h_self_of_nhds_2 : ((bounded_chart_structure F₁ ⊓ bounded_chart_structure K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((galois_discriminant_cond F₁).1.trans_le fr) ((galois_discriminant_cond K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at choice_cp_log_q_bound
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have c0_prime_bound : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using gamma_bound_to_self_bound)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((choice_cp_log_q_bound ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (valuation_integrality_spectral.B.nat_cast_le_X_pow c0_prime_bound _) (by linarith))) _)) _
    push_cast at def_delta_weighted_term h_zero_set_cover one_le_y_x ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]

end almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine

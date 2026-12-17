import Proofs.smooth_deriv_bounds
import Proofs.congruence_subgroup_det
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Asymptotics almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open frobenius_lift_framework (integrated is_clearable_by_scaling map_int_to_rat trace_JAJA)
open W (Le nonvanishing_up_to_scalar integrality_conditions_main)
open E (vector_field_and_frame_conditions)
open almost_complex_lattice_automorphic.transfer_structure_congruence (relation_M_transitive relation_M_symmetric congruent_mod_N_refl approx_cong_mul commutativity_of_invertible_product)
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {σ : ℂ ≃+* ℂ} {x y : vec_2 D.n ℝ}

theorem fixed_element_existence {k : vector_field_and_frame_conditions} (h : C.monotone_predicate_le k y) (e : ∀ a ∈ k, σ a = a) : ∃ u, C.is_Galois_equivariant_pair σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, q⟩ := (C.ex 3 σ three_pos dvd_rfl (e _ h.2.2.1)).imp_left (· y h.1)
  have q := q y x u m c
  obtain ⟨a, n⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne y h.1)
  obtain ⟨γ, g, z⟩ := ((card_le_two_pow_T C).sep x q.2.1 y h.1).1 (rel_from_commuting_products ((theta_nonzero_equiv_under_relation q a).2 n) n fun b =>
    (e _ (h.2.2.2 b a)).symm.trans (sigma_preserves q a b))
  have := ((transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) σ y x u m).2.2.1 γ g).1
  rw [← z] at this
  exact ⟨_, this⟩
theorem extend_by_default {N u u₀ x'} (p : 0 < N) (h : C.transfer_relation_at_N σ u N x' x) (m : C.is_Galois_equivariant_pair σ x x u₀) :
    ∃ γ ∈ D.tag_of 3, x' = multiplicative_action_instance γ x ∧ congruent_mod_n N (u N * γ.1) (u₀ N) := by
  obtain ⟨v, a, c⟩ := h
  obtain ⟨v', a', i⟩ := C.inv _ _ _ _ a
  have := C.mul _ _ _ _ _ _ _ m a'
  rw [RingEquiv.self_trans_symm] at this
  obtain ⟨γ, g, e, q⟩ := (C.one x (C.wf _ _ _ _ m).1 _ _).1 this
  have := approx_cong_mul (commutativity_of_invertible_product (i N p)) (congruent_mod_N_refl (A := u₀ N))
  rw [one_mul, mul_assoc] at this
  exact ⟨γ, g, e, relation_M_transitive (relation_M_symmetric (approx_cong_mul c (q N p))) this⟩
theorem rational_num_bound {ρ m E n w B d s Y : ℝ} {a b : ℕ} (product_triple_homomorphism : 0 < ρ) (mu_prime_at_base : 0 < E) (n0 : 0 ≤ n) (w_is_grade_zero : 0 ≤ w) (e_base_sequence : 0 ≤ B) (d0 : 0 ≤ d)
    (s0 : 0 ≤ s) (homogeneous_valuation_norm_bounds : 2 ≤ Y) (h1 : E ≤ Y) (h2 : d ≤ Y) (h3 : s ≤ Y ^ a)
    (h : ρ * m / E - E * (ρ * (n * w)) ≤ 2 * d * s * (ρ * (n * B) + ρ * (n * w) * Y ^ b)) :
    m ≤ n * (w + B) * Y ^ (a + b + 4) := by
  have eigenvalue_condition_pullback : 1 ≤ Y := one_le_two.trans homogeneous_valuation_norm_bounds
  have k : m ≤ E * (n * (E * w + 2 * d * s * (B + w * Y ^ b))) := le_of_mul_le_mul_left (by
    rw [sub_le_iff_le_add, div_le_iff₀ mu_prime_at_base] at h
    exact h.trans_eq (by ring)) product_triple_homomorphism
  have a1 := one_le_pow₀ (n := a + b) eigenvalue_condition_pullback
  have a2 := one_le_pow₀ (n := b) eigenvalue_condition_pullback
  calc m ≤ Y * (n * (Y * Y ^ (a + b) * (w + B) + 2 * Y * Y ^ a * (B * Y ^ b + w * Y ^ b))) := by
        refine k.trans ?_
        gcongr
        exacts [h1.trans (le_mul_of_one_le_right (by positivity) a1), le_add_of_nonneg_right e_base_sequence, le_mul_of_one_le_right e_base_sequence a2]
    _ = n * (w + B) * (Y ^ (a + b + 2) * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show 3 ≤ Y ^ 2 by nlinarith) (by positivity)).trans_eq
        (by ring)) (by positivity)

theorem property_holds_quadratic_form_packing_bounds_2 (S : zeta_measure_structure) : main_hypothesis_bundle S := by
  intro pf main_composite_vanishing_transfer det_continuity residue_field_frobenius_power_identity cls co_exp_ad_eq_xi h_coeff_integrality D cr
  obtain ⟨c, hc⟩ := h_coeff_integrality D cr
  refine ⟨2 * D.n ^ 2 + 2 * c + 4, fun X B N k x y p v E n w m ψ lv fintype_index alg_independent_y ho hX e_base_sequence st h o tower_one_lower_bound => by_contra fun ne => ?_⟩
  generalize S.C D = C at hc fintype_index alg_independent_y ho st h o
  obtain ⟨triangular_action_conditions, projective_three_points, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (card_le_two_pow_T C).full
  have list_to_fin_function : ∀ i, D.symplectic_change_of_basis N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(card_le_two_pow_T C).jet_implies i, fun γ g => (transcendence_flatness_framework.P.componentwise_preserves_property wt i).2 γ (transfer_structure_congruence.set_antitone_in_M projective_three_points g)⟩
  obtain ⟨r, height_zero_real, matrix_conjugate⟩ := det_continuity D C N k₀ triangular_action_conditions projective_three_points wt
  obtain ⟨e, f, e0, theta_specialization, hf⟩ := residue_field_frobenius_power_identity D _ (C.θ 3) N k₀ w n B ψ list_to_fin_function h r height_zero_real
  obtain ⟨cl, s, s1, s2, cancellation_mod_three⟩ := cls D p E N v.hp.1 cp
  have nz := (card_le_two_pow_T C).model.ne
  have extended_sum_with_sigma : ∀ g ∈ compatible_subring_structure D p E N, integrality_conditions_main g y ∈ D.X := fun g q => q.1.2 y alg_independent_y.1
  have ac : ∀ (γ : gl_int D.n) g, integrality_conditions_main (map_int_to_rat γ.1 * g) y = multiplicative_action_instance γ (integrality_conditions_main g y) := fun γ g => (transitivity_of (int_vec_to_rat γ) g y).trans (of_scalar_gamma γ _)
  obtain ⟨-, j, -, A_succ2_E1, -⟩ := st 0 0 0 ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have mu_prime_at_base : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le A_succ2_E1)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have schwarz_form_and_metric_smoothness := ho.1
  have := pf p v k _ _ s (fun g => f (integrality_conditions_main g y)) (fun g => C.θ 3 (integrality_conditions_main g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) alg_independent_y.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (extended_sum_with_sigma g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (rational_num_bound (ρ := r * e) (by positivity) mu_prime_at_base n.cast_nonneg w.cast_nonneg e_base_sequence d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ mu_prime_at_base.le (by linarith) _))) ?_).not_gt tower_one_lower_bound
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (extended_sum_with_sigma g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (transfer_structure_congruence.set_antitone_in_M projective_three_points a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y alg_independent_y.1 X g _ schwarz_form_and_metric_smoothness ⟨nz y alg_independent_y.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.matrix_determinant_and_nullspace.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := fixed_element_existence C alg_independent_y hσ
  obtain ⟨u₀, h_setoid⟩ := fixed_element_existence C fintype_index hσ
  have power_p_minus_one_in_closure := hσ _ alg_independent_y.2.2.1
  obtain ⟨f', h_tangent_struct, hf'⟩ := matrix_conjugate σ y y u _ _ f power_p_minus_one_in_closure mu theta_specialization fun x q => (hf x q).1
  generalize r * (e * n * w) = K at theta_specialization h_tangent_struct hf hf' ⊢
  obtain ⟨x', over_morphism_component_properties⟩ := surj_onto_image C triangular_action_conditions projective_three_points mu x fintype_index.1
  obtain ⟨γ, g, rfl, cg⟩ := extend_by_default C triangular_action_conditions over_morphism_component_properties h_setoid
  obtain ⟨v', h_exists_32, matrix_map_subtype⟩ := over_morphism_component_properties
  obtain ⟨α, j, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, l⟩ := st K _ f' ⟨h_tangent_struct.1, fun x q => by
      obtain ⟨x₁, over_morphism_component_properties⟩ := surj_onto_image C triangular_action_conditions projective_three_points mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ over_morphism_component_properties
      exact valuation_bound_from_le v ((congrArg₂ (Le _ K) t2 t1).mpr (smul_le_mono (le_automorphism_invariant (hf _ (C.wf _ _ _ _ over_morphism_component_properties.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [h_tangent_struct.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.covering_condition_weight_decomposition_proximity.theta_eq_smul list_to_fin_function a q))]; rfl⟩
    (main_composite_vanishing_transfer D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      triangular_action_conditions projective_three_points power_p_minus_one_in_closure h_exists_32 (fun i => by cases i; exacts [⟨theta_specialization, h_tangent_struct⟩, ⟨power_of_bounded_function_q_submodule_and_formal_series (list_to_fin_function _) K, power_of_bounded_function_q_submodule_and_formal_series (list_to_fin_function _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, relation_M_transitive b matrix_map_subtype⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (scaled_sum_in_lattice g fintype_index.1)).2.2 m fun δ a => by
        rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2]
        refine o _ (mul_mem (transfer_structure_congruence.set_antitone_in_M projective_three_points a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, h_setoid⟩ (relation_M_transitive (approx_cong_mul congruent_mod_N_refl ?_) cg)
        simpa using approx_cong_mul (unit_in_set_implies_coprime a) (congruent_mod_N_refl (A := γ.1))))
  obtain ⟨g', q, over_morphism_component_properties⟩ := co_exp_ad_eq_xi D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := cancellation_mod_three g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ over_morphism_component_properties
  have n1 := nz _ (extended_sum_with_sigma _ q)
  rw [ac, Z.covering_condition_weight_decomposition_proximity.theta_eq_smul list_to_fin_function a (extended_sum_with_sigma _ (s2 q₀))] at t1 n1
  rw [ac, theta_specialization.2 δ a _ (extended_sum_with_sigma _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q

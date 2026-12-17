import Proofs.valuation_eval_auxiliary
import Proofs.galois_approximation_bounds_3
import Proofs.quadratic_form_packing_2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Asymptotics almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open frobenius_lift_framework (integrated is_clearable_by_scaling map_int_to_rat trace_JAJA)
open W (Le nonvanishing_up_to_scalar integrality_conditions_main)
open E (vector_field_and_frame_conditions)
open almost_complex_lattice_automorphic.transfer_structure_congruence (relation_M_transitive relation_M_symmetric congruent_mod_N_refl approx_cong_mul commutativity_of_invertible_product)
theorem doubling_bound_step (S : zeta_measure_structure) (pf : is_bounded_degree_poly_eval) (main_composite_vanishing_transfer : forall_D_t_T_o_m_x_R) (det_continuity : theta_scaling_existence_prop) (residue_field_frobenius_power_identity : homogeneous_reduction_mod_p) (cls : list_extension_existence) (co_exp_ad_eq_xi : period_axiom) {D : data_bundle_almost_complex_lattice_automorphic} {c : ℕ} (hc : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_conj_from_valuation_extension_auxiliary_evaluations_2 S D c) :
    fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_conj_from_valuation_extension_auxiliary_evaluations_3 S D (2 * D.n ^ 2 + 2 * c + 4) := by
  replace hc := fun y a => hc y a
  refine fun X B N k x y p v E n w m ψ lv fintype_index alg_independent_y ho hX e_base_sequence st h o tower_one_lower_bound => by_contra fun ne => ?_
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
namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open frobenius_lift_framework (rule_entry OpSubgroupStructure integrated matrix_reduction_relation map_int_to_rat)
open W (integrality_conditions_main nonvanishing_up_to_scalar)
open lie_adjugation_intertwining (compatible_embedding_structure support_function_maximizer_membership complex_structure_data)
theorem existence_of_bounded_parameter_quadratic_form_packing_bounds {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (S : zeta_measure_structure) (compatibility_condition_holds_lattice_conjugation_properties : analytic_functions_and_graded_rings.compatibility_condition_analytic_functions_and_graded_rings) (vanishing_characterization : analytic_functions_and_graded_rings.vanishing_characterization_analytic_functions_and_graded_rings) (pl : rational_pullback_bounds_axioms) (cls : list_extension_existence) (seminorm_vanishes_on_j : matrix_determinant_diophantine_approximation.algebraic_closure) {D₀ : data_bundle_almost_complex_lattice_automorphic} (cr : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D₀)
    {n c₁ c₂ c₃ : ℕ} (_ : D₀.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₁ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₂ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₃ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (holds_quadratic_form_packing_bounds : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_triple_from S D₀ n c₁) (aux : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_4 S n c₂)
    (lp : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_conj_from_valuation_extension_auxiliary_evaluations_3 S D₀ c₃) : ∃ c ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_conj_from_valuation_extension_auxiliary_evaluations_4 S D₀ n c := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_destructured_2, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, _, he⟩ : ∃ e ≤ fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + quadratic_form_expr U (polynomial_expression_quadratic_form_packing_bounds c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (fast_growing_bounds_algebraic.gl_scaling_invariance.aeval_exponent_bound ((4 * .X ^ 2 + .X + quadratic_form_expr .X (polynomial_expression_quadratic_form_packing_bounds c₂ .X + 1)) ^ c₂)).imp fun e h => ⟨h.1.trans (by
      simp only [quadratic_form_expr, polynomial_expression_quadratic_form_packing_bounds, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by with_reducible assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up (by with_reducible assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound), fun U q => le_of_eq_of_le ?_ (h.2 U q)⟩
    simp only [quadratic_form_expr, polynomial_expression_quadratic_form_packing_bounds, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  have mul_e2_eq_self : 2 * D₀.n ^ 2 ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  generalize 2 * D₀.n ^ 2 = a at cls mul_e2_eq_self
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 star_preserves_lie_bracket one_point_to_k one_point_to_pair_snd x_proj_special _ cp hX st st' ad_orthogonality transfer_prop_b
  obtain ⟨h_remaining_16, bounded_of_succ, lv, span_of_pair, iterated_schwartz_lemma_alg_closed, lambda_slope, ι, Y₀, h_eval_nonzero, box_nat, hA⟩ := id s0
  have real_power_identity : ∀ q, M.Coprime q → OpSubgroupStructure q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have g_indexed_property_equiv := real_power_identity p (Nat.coprime_mul_iff_right.1 cp).1
  have inf_step_bound_mid := real_power_identity p' (Nat.coprime_mul_iff_right.1 cp).2
  have mu_prime_at_base := weighted_sum_implies_E_positive st
  obtain ⟨etale_mod_p_lifting, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨ring_axiom_rules, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 g_indexed_property_equiv.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 inf_step_bound_mid.2.2
  have fin : ∀ Q : vec_2 D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (integrality_conditions_main (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ support_function_maximizer_membership D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ special_mu_set A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (transfer_prop_b (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [pushforward_witness_existence (m₁ (a α i)) (m₂ (a' α i)), pushforward_witness_existence (zero_set_in_family mu_prime_at_base) (zero_set_in_family mu_prime_at_base)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, x_in_eigenspace.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! tower_one_lower_bound
  have psi_alpha : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (nat_plus_one_le_pow_of_two_le span_of_pair (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans span_of_pair)) l')
  rw [pow_mul, pow_mul] at tower_one_lower_bound
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at tower_one_lower_bound psi_alpha
  push_cast at psi_alpha
  have variable_inr : 0 ≤ a * X := by positivity
  have unit_X_power : X ≤ U := (pow_one X).symm.trans_le (psi_alpha X 1 (by linarith) (by linarith) (by omega))
  have derivation_integrality := span_of_pair.trans unit_X_power
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, span_inclusion, ch, w₁, w₂, lw, pb⟩ := holds_quadratic_form_packing_bounds D ι Y₀ h_remaining_16 bounded_of_succ h_eval_nonzero
  have base_u_squared : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (psi_alpha (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have tail_zero_implies_bounded := base_u_squared w (le_self_add.trans em.pos.2.2.2.2)
  have projective_bounded_module := base_u_squared r (le_add_self.trans em.pos.2.2.2.2)
  have base_u_squared_2 := base_u_squared w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ compatible_subring_structure D₀ p E (M ^ 3), rho_structure ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := matrix_product_denominator_bound (hA α i).1 lv.1 (hA α i).2.1 (fractional_ideal_det_implies q) dg
    obtain ⟨p1, p2, two_pow_le_ack_three, -, f, pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition⟩ := pb _ _ bound_iterated k_leq_R_bound (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, two_pow_le_ack_three, by linarith, f, pow_four_le_two_pow, ad_H_is_diagonalizable, fun i => monotonicity_in_bound (hecke_Hv_satisfies_condition i) (psi_alpha _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have pi_type_subset : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ compatible_subring_structure D₀ p E (M ^ 3) → ↑t ⊆ compatible_subring_structure D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(special_mu_set A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := x_in_eigenspace.1 m
    rw [matrix_product_composition_filtered_ring_approximation]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have one_le_I_one : ↑({1} : Finset (sq_matrix D₀.n ℚ)) ⊆ compatible_subring_structure D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ zero_set_in_family mu_prime_at_base
  obtain ⟨Ξ, h_xi_subset, i0, i_two_ge_one, inv_gamma_mul_eq_one, h_lift_cond_2⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (integrality_conditions_main · x) ⊆ Ξ ∧ special_mu_set A {1} s₁ y ⊆ Ξ ∧ special_mu_set A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (integrality_conditions_main · x) ∪ special_mu_set A {1} s₁ y ∪ special_mu_set A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x one_point_to_k.1.1) fun m => pi_type_subset one_le_I_one m₁ one_point_to_pair_snd.1.1 m) fun m => pi_type_subset m₁ m₂ x_proj_special.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, log_n_upper_bound span_of_pair lambda_slope etale_mod_p_lifting n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (product_image_card_bound _ _ _ _))) (product_image_card_bound _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, matrix_entry_bound_conjTranspose, wr⟩ := ch Ξ h_xi_subset
  have p_adic_prime_nonzero : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at h_lift_cond_2
  replace matrix_entry_bound_conjTranspose := monotone_in_bound_schwarz_lemma_monotonicity_4 matrix_entry_bound_conjTranspose (psi_alpha _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := vector_bound_propagation matrix_entry_bound_conjTranspose
  have hp : ∀ b ∈ A.image (integrality_conditions_main · x), nonvanishing_up_to_scalar (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (zero_set_in_family mu_prime_at_base))).1 x one_point_to_k.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact monotone_in_bound_schwarz_lemma_monotonicity_3 (hs _ (h_xi_subset (i0 m)) _ (this (implies_nonvanishing_schwarz_lemma_monotonicity em (h_xi_subset (i0 m))) (bounded_growth_implies_nonvanishing one_point_to_k.1.1 one_point_to_k.2.1)))
      (by nlinarith [mul_le_mul base_u_squared_2 unit_X_power (by linarith) (by linarith)])
  obtain ⟨K, K0, F, main_upper_bound_expression, approx_zero_diophantine_approximation_main_3, tail_span, shift_deriv, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h bounded_of_succ ⟨⟨r, _, z, (base_u_squared _ le_rfl).trans UY, em, span_inclusion,
    monotone_in_bound_schwarz_lemma_monotonicity_4 matrix_entry_bound_conjTranspose UY⟩, wr, lv, by linarith, by linarith, h_xi_subset, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (special_mu_set A s₁ s₂ x') d Z R (quadratic_form_expr w (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1)) 0 hp
    (ad_orthogonality.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ polynomial_expression_quadratic_form_packing_bounds c₂ U by rw [polynomial_expression_quadratic_form_packing_bounds]; positivity)
        have := ZX.trans unit_X_power
        have : 0 ≤ polynomial_expression_quadratic_form_packing_bounds c₂ U := by rw [polynomial_expression_quadratic_form_packing_bounds]; positivity
        simp only [quadratic_form_expr]
        push_cast
        gcongr) (he U derivation_integrality)) d.cast_nonneg) tower_one_lower_bound)
  have block_embed : ∀ α ∈ A, ∀ δ ∈ D₀.tag_of (M ^ 3), ∃ γ ∈ Γ, ∀ (g : sq_matrix D₀.n ℚ) u, integrality_conditions_main (α * (map_int_to_rat δ.1 * g)) u = multiplicative_action_instance γ (integrality_conditions_main (α * g) u) :=
    fun α i δ q => ((compatibility_condition_holds_lattice_conjugation_properties D₀ D n X Γ M A h_destructured_2 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, matrix_product_composition_filtered_ring_approximation, mapped_eval_equals_eigenvalue]⟩
  have delta_mul_preserves_relation := (vanishing_characterization D).2.2 Γ lv.2.2.2 _ F main_upper_bound_expression
  have construct_submodule_family : ∀ {q} (u : rule_entry q) (t₀ t₁ : Finset (sq_matrix D₀.n ℚ)) u₀ u₁ (j : ℕ), OpSubgroupStructure q (M ^ 3) → complex_structure_data S M 𝒢 k X u₀ → complex_structure_data S M 𝒢 k X u₁ →
      matrix_reduction_relation (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ compatible_subring_structure D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.tag_of 3,
        ∃ δ ∈ D₀.tag_of (M ^ 3), ∃ g' ∈ t₀, map_int_to_rat γ.1 * g * map_int_to_rat γ⁻¹.1 = map_int_to_rat δ.1 * g') →
      (∀ g ∈ compatible_subring_structure D₀ q E (M ^ 3), ∃ δ ∈ D₀.tag_of (M ^ 3), ∃ g' ∈ t₁, g = map_int_to_rat δ.1 * g') → special_mu_set A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, integrated D F (integrality_conditions_main (α * g) u₀) ((K + j) * (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, integrated D F (integrality_conditions_main (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 matrix_conjugate ad_scaling_real_extended sub o α i
    by_contra! no
    obtain ⟨k', G, span_of_algebra_map_image, constraint_function, cone_membership_divisibility, norm_squared_bound, h_coeff_bound_5⟩ := shift_deriv j (special_mu_set {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := x_in_eigenspace.1 m
      sub (x_in_eigenspace.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := x_in_eigenspace.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G constraint_function.1.1
      ((seminorm_vanishes_on_j _ _ _ _ _ _ _ _ _ _ z one_pos cone_membership_divisibility).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.matrix_determinant_and_nullspace.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, inv_apply_2⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := star_preserves_lie_bracket γ c (aeval_monomial_in_V lq.1 𝒢 (inv_apply_2 _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := matrix_conjugate g m γ c
        obtain ⟨γ₁, c2, e1⟩ := block_embed α i δ c1
        have extended_sum_with_sigma := (pb α i g' (m0 m')).1.2 _ (scaled_sum_in_lattice c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (scaled_sum_in_lattice c p0.1.1)).2 _ (h_coeff_bound_5 _ extended_sum_with_sigma _ ((delta_mul_preserves_relation γ₁ c2 _ extended_sum_with_sigma _).1 ?_))
        have := (delta_mul_preserves_relation γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change integrated D F (multiplicative_action_instance γ₁ (integrality_conditions_main (α * g') _)) _
        change integrated D F (multiplicative_action_instance γ' (integrality_conditions_main (β * g) _)) _ at this
        rwa [← e1, ← e', ← mapped_eval_equals_eigenvalue, ← matrix_product_composition_filtered_ring_approximation, Matrix.mul_assoc, Matrix.mul_assoc, inverse_property, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, matrix_product_composition_filtered_ring_approximation, mapped_eval_equals_eigenvalue]) (by
        push_cast
        simp only [mul_one]
        exact main_inequality_bound_quadratic_form_packing_bounds derivation_integrality (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (psi_alpha _ _ E.cast_nonneg (by linarith) (by omega)))) span_of_algebra_map_image
          (base_u_squared w₁ (le_self_add.trans lw)) base_u_squared_2 (psi_alpha _ _ (by positivity) (by linarith) (by omega)) projective_bounded_module)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := ad_scaling_real_extended g c
    obtain ⟨δ', c2, g', m', e'⟩ := matrix_conjugate g₀ m δ⁻¹ (transfer_structure_congruence.set_antitone_in_M lq.2.1 (inv_mem c1))
    obtain ⟨γ, abs_le_one_cases, e1⟩ := block_embed α i _ (mul_mem c1 c2)
    have mm := x_in_eigenspace.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := integrality_conditions_main (α * g' * g₁) u₁)⟩
    have e2 : integrality_conditions_main (α * g₀) (integrality_conditions_main (map_int_to_rat δ.1 * g₁) u₁) = multiplicative_action_instance γ (integrality_conditions_main (α * g' * g₁) u₁) := by
      rw [matrix_product_composition_filtered_ring_approximation (α * g'), ← e1, mul_integral_extension_automorphism_2, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (map_int_to_rat δ.1),
        ← Matrix.mul_assoc (map_int_to_rat δ.1), show map_int_to_rat δ.1 * map_int_to_rat δ⁻¹.1 = 1 from gamma_map_mul_inverse δ, Matrix.one_mul, matrix_product_composition_filtered_ring_approximation (map_int_to_rat δ.1), ← matrix_product_composition_filtered_ring_approximation,
        Matrix.mul_assoc]
    have := constraint_function.2 γ⁻¹ (inv_mem abs_le_one_cases) _ (scaled_sum_in_lattice (lv.2.2.2 abs_le_one_cases) (h_xi_subset (sub (x_in_eigenspace.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [transfer_structure_congruence.action_inv_right, ← e2, show G (integrality_conditions_main (α * g₀) (integrality_conditions_main (map_int_to_rat δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact norm_squared_bound _ mm this
  obtain ⟨h_dense_subspace, l, fr, q⟩ := fin (integrated D F · (w * K)) (construct_submodule_family v' s₁ s₂ y x' _ inf_step_bound_mid one_point_to_pair_snd x_proj_special st' m₁ n₁
    (fun g m γ c => e₁ _ (ring_axiom_rules g (m₁ m) γ c).1) e₂ inv_gamma_mul_eq_one fun α i => by
      obtain ⟨_, m, o⟩ := construct_submodule_family v {1} s₁ x y ((K + w * K) * (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1) + w * K) g_indexed_property_equiv one_point_to_k one_point_to_pair_snd st one_le_I_one (Nat.one_le_pow _ _ mu_prime_at_base)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← mul_integral_extension_automorphism_2, mul_inv_cancel, Matrix.mul_one]⟩) e₁ i_two_ge_one
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [quadratic_form_expr]; ring)).mp (approx_zero_diophantine_approximation_main_3 _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := tail_span h_dense_subspace (fun b m => ⟨1, one_mem _, b, (q b m).2, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one b).symm⟩) l fr
  exact o (q b m).1
end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q

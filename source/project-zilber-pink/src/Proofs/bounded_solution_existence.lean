import Proofs.automorphism_valuation_transfer
import Proofs.analytic_section_covering
import Proofs.symplectic_kernel_transcendence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer.I (analytic_set_structure family_of_points evaluation_set_is_closed xi_i_in_T_span norm_xi_bound norm_le_total_norm eventually_for_mvpoly rank_preserved_under_injective_rename size eval_mul_X0_identity)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bezout_coprime_data eval_mod_p)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (algebra_extension_step val_map_mul val_map_pow val_phi_finset_prod val_phi_aeval val_phi_zero aeval_in_subfield)

theorem ext_galois_basis {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {ev : integral_closure_with_rationals T →+* ℂ} (block_embed : algebra_extension_step) (op : matrix_quadratic_form_bounds.number_theoretic_transfer.embedding_continuity) (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) {Q : bezout_coprime_data (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : integral_closure_with_rationals T →+* ℂ) k, eval_mod_p (Q.P k) (matrix_to_complex fun i => val φ (T i)) (val φ (ξ k)) = 0) {i} {F : Set ℂ} (hF : F.Finite)
    (hi : ∀ φ : integral_closure_with_rationals T →+* ℂ, val φ (ξ i) ∈ F) : analytic_set_structure Q ({x | x.2 i = S i} ∩ family_of_points T ξ) := by
  classical
  have a1 := xi_i_in_T_span h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (evaluation_set_is_closed block_embed h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [matrix_to_complex])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds ((hF.diff (t := {S i})).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 h0))))]
      with w ⟨ψ, p1, p2, two_pow_le_ack_three⟩
    exact ⟨_, p2, by_contra fun h => two_pow_le_ack_three ⟨hi ψ, h⟩, ψ, funext fun o => by simp [matrix_to_complex, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_xi_bound h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, matrix_to_complex] using norm_le_pi_norm w (finSuccEquiv n l)

theorem block_to_move_alt (chart_data_nonempty : group_action_analytic_solution.domain_topology_conditions) (ub : group_action_analytic_solution.derivation_approximation_framework) (c0 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set) (action_preserves_C : group_action_analytic_solution.field_ring_hom_injective_nonsingular_lift) (c2 : group_action_analytic_solution.connected_component_subgroup) (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (block_embed : algebra_extension_step) (eqn : h_zero_set_characterization)
    (re : matrix_quadratic_form_bounds.number_theoretic_transfer.definable_lattice_transfer) (lt_def_2 : matrix_quadratic_form_bounds.number_theoretic_transfer.definable_set_for_groups) (op : matrix_quadratic_form_bounds.number_theoretic_transfer.embedding_continuity) : function_growth_property := fun D C ζ epsilon_M m n _ => by
  classical
  choose 𝓔 A_succ2_E1 using eqn D C ζ epsilon_M
  obtain ⟨P, poly_q, lie_adjoint_and_bilinear_forms⟩ := epsilon_M.1
  obtain ⟨nat_matrix_to_real, R⟩ := re m
  obtain ⟨c, Eq⟩ := lt_def_2 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_for_mvpoly (P.aeval (.X (none : Option (Fin (C.r 3)))))).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_for_mvpoly f))
  obtain ⟨ch, hc⟩ := chart_data_nonempty D
  obtain ⟨a₀, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → sq_matrix D.n (ZMod 4))ˣ = K
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * nat_matrix_to_real), fun L _ _ _ I T ξ x S X Z ev N dt one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  have c0_prime_bound := dt.two
  have monomial_to_poly : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * nat_matrix_to_real) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := xi_i_in_T_span dt.mod
  obtain ⟨one_le_y_x, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self c0_prime_bound).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (c0_prime_bound.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds) _ (rank_preserved_under_injective_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le c0_prime_bound fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      norm_le_total_norm dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have witt_index_inr_inr_inr_inl : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_mono_bound_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((integer_matrix_properties.X 0).mul pm_identity).mono (witt_index_inr_inr_inr_inl.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := ext_galois_basis block_embed op dt.mod (Q := Q) (fun φ i => field_extension_rational_function_closure φ i _ (by
    simp [val_map_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ one_le_y_x ((e S).trans (dt.loc.1 ▸ lie_adjoint_and_bilinear_forms)))
      rw [val_phi_aeval φ a1, e, val_phi_zero] at this
      exact poly_q.mem_rootSet.2 this
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -⟩ := ub D ch 3 a₀ ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality _ _ _ three_pos (base_three_property_automorphism_valuation_transfer C) T₀ t1 _
    (Finset.subset_insert I.c₀ T₀) _ (Finset.mem_insert_self _ _)
  have n0 : ∀ p ∈ family_of_points T ξ, eval p.1 (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 → ∀ j, ∏ c ∈ T₀, p.2 (I.u j c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j
    obtain ⟨G, -, e⟩ := dt.div
    rw [h1, eval_mul_X0_identity, map_mul, aeval_X, e, val_map_mul φ (a1 _) (aeval_in_subfield _ a1 G)] at h
    have := pow_ne_zero A (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    rw [← val_map_pow φ (a1 _), ← t2 j, val_map_mul φ (a1 _) (prod_mem fun _ _ => a1 _), val_phi_finset_prod φ _ fun _ _ => a1 _] at this
    simpa only [h2] using right_ne_zero_of_mul this
  have om : ∀ y ∈ D.X, C.θ 3 y I.c₀ ≠ 0 → ∀ u, proportional_entries_from (C.θ 3) I.c₀ y = u → ∏ c ∈ T₀, u c ≠ 0 → ∏ c ∈ insert I.c₀ T₀, u c ≠ 0 ∧
      ch.cd y ∈ U.Ω ∧ U.x (ch.cd y) = fun o => o.elim (∏ c ∈ insert I.c₀ T₀, u c)⁻¹ u := by
    rintro y h h0 _ rfl e
    have z : ∀ c ∈ insert I.c₀ T₀, C.θ 3 y c ≠ 0 := (Finset.forall_mem_insert _ _ _).2
      ⟨h0, fun c a => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 e c a)⟩
    refine ⟨Finset.prod_ne_zero_iff.2 fun c a => div_ne_zero (z c a) h0, double_submodule_via_product.ge ⟨(ch.bij.2 y h).1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (ch.bij.2 y h).2.1]; exact ⟨h, Finset.prod_ne_zero_iff.2 z⟩
    refine (congrFun triple_product_of_t_minus_one_is_zero _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [theta_series_lie_algebra.good_uniformization_hypotheses.dx_ratio_eq_co_ratio, proportional_entries_from, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (matrix_to_complex fun i => val ev (T i), S) ∈ family_of_points T ξ := ⟨ev, rfl, fun i => (dt.mod.eval_linear_map_equals_eval i).symm⟩
  have p1' : eval (matrix_to_complex fun i => val ev (T i)) (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 := fun h => q_bracket_bound (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (h_mono_bound_4 Z ((monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)) ((eval_mul_X0_identity _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.tag_of 3 →* sq_matrix D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.tag_of 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary⟩ := main_covering_existence_automorphism_valuation_transfer c0 action_preserves_C c2 b U u1 u4 (φ.compLeft Bool).toHomUnits ev_negation_identity four_arg_typed_product
    (fun s j o => o.elim (∏ c ∈ insert I.c₀ T₀, s (I.u j c))⁻¹ fun c => s (I.u j c)) (fun p hp h j => by
      have analytic : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      obtain ⟨y, h1, h2, h3⟩ := (A_succ2_E1 I.c₀ (fun c => p.2 (I.u j c)) ⟨T₀, t1, n0 p hp.2 h j⟩).1 fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (I.u j) f (y2 _ f hf) (by
          rw [aeval_rename, ← (A_succ2_E1 I.c₀ _ ⟨T₀, t1, n0 _ p0 p1' j⟩).2 ⟨_, (dt.loc.2 j).1, (dt.loc.2 j).2.1,
            (funext (dt.loc.2 j).2.2).symm⟩ f hf, ← dt.loc.1]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_phi_aeval φ a1, ← funext h2, val_phi_zero, aeval_rename] at this
        rw [← this, ← dt.loc.1, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)
      have := om y h1 h2 _ h3 (n0 p hp.2 h j)
      exact ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => analytic _).fun_inv this.1) fun c => analytic _,
        _, this.2⟩) (p := (_, fun q => ch.cd (x q.1) q.2, S)) p1' ⟨rfl, p0⟩ fun j => (om _ (dt.loc.2 j).1 (dt.loc.2 j).2.1 _
          (funext (dt.loc.2 j).2.2).symm (n0 _ p0 p1' j)).2
  refine ⟨e_is_idempotent ⟨_, _, _, _, a₀, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, _, ch.op.1, h₁, h₂⟩, ⟨fun j v => ch.pt (v.curry j),
    Pi.evalMonoidHom _, fun j v h => ⟨(ch.bij.1 _ (h j)).1, fun γ => (congrArg ch.pt
    ((product_action_curry γ h j).trans ((group_action_analytic_solution.extend_action_on_domain _ (h j)).trans (pair_relation_preserves_integrality.1 _ _).1))).trans (ch.bij.2 _ (action_preserves_set_analytic_inverse_branch _ (ch.bij.1 _ (h j)).1)).2.1⟩,
    fun j v h => ((ch.B.mulVecLin.toContinuousLinearMap.analyticAt _).comp (analyticAt_curry_bool j v)).congr (((group_action_analytic_solution.main_structure_unitary_approximation_setup.op _).eventually_mem
      h).mono fun w k => (congrArg _ (ch.bij.1 _ (k j)).2.symm).trans (ch.bij.2 _ (ch.bij.1 _ (k j)).1).2.2)⟩, J, 𝒮, Γ,
    ⟨⟨dt.mod.basis, a1⟩, ⟨q_bracket_bound, size p1 (rank_preserved_under_injective_rename (h_mono_bound_4 _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self c0_prime_bound).le) (monomial_to_poly (Nat.le_add_right _ _))), (p1 _ J _ _ pm_identity).1.trans
        (monomial_to_poly (by omega))⟩, ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, fun w => (integer_null_vector_existence_result w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(existence_bound_lie_auxiliary p h).1.1.trans dt.loc.1, fun j => ?_⟩, (existence_bound_lie_auxiliary p h).1.2⟩, pointwise_has_witness⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self c0_prime_bound).le).trans ((pow_add X m K).ge.trans (monomial_to_poly (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (double_submodule_via_product.le ((existence_bound_lie_auxiliary p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((existence_bound_lie_auxiliary p h).2 j).2.symm.trans (congrFun triple_product_of_t_minus_one_is_zero _)) (some c)⟩

end almost_complex_lattice_automorphic.H.E

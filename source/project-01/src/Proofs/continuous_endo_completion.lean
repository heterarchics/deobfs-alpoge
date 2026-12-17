import Proofs.manifold_chart_structure
noncomputable section
open Filter Topology UniformSpace
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace iterated_tower_bounds
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
def continuous_linear_map_to_module_end : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S where
  toFun := to_end
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem aeval_comp_C_eq_algebraMap (x : S →L[ℂ] S) (s : S) : x.completion (s : Completion S) = (x s : S) := by simp
theorem mu_smul (x y : S →L[ℂ] S) (u : Completion S) : (x * y).completion u = x.completion (y.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (x * y).completion.continuous (x.completion.continuous.comp y.completion.continuous)
  | ih a => rw [aeval_comp_C_eq_algebraMap, aeval_comp_C_eq_algebraMap, aeval_comp_C_eq_algebraMap]; rfl
theorem index_type_constructor (pl : spectral_decomposition_axioms) (G_i_w_is_eval : structural_identities_prop) (transition_matrix_entry : orthogonal_complement_solvability_prop) (term_mul : basis_characterization_prop) (P : operator_data_spectral_sl2_analytic S) (conditional_select : P.main_hypothesis_hodge_spectral_operators_and_structures) {r : ℕ} {b : Fin r → Completion S}
    (fb : P.matrix_submodule_retraction b) {n k : ℕ} (bound_q_P : is_nodal_root n (P.N - P.h)) (block_count_with_ceil : is_nodal_root n (P.N + P.h)) {a : S} (ha : (a : Completion S) ∈ P.joint_orthogonal_complementᗮ)
    (h0 : P.d_minus a = 0) (h1 : probability_x n 1 (P.N - P.h) a = a) (h2 : probability_x n k (P.N + P.h) a = a)
    (reg : ∀ u, operator_data_spectral_sl2_analytic.structure_good_function P.d_minus u a → (probability_x n 0 (P.N - P.h)).completion u = u → ∃ s : S, (s : Completion S) = u ∧ P.d_minus s = a) :
    ∃ s : S, (s : Completion S) ∈ P.joint_orthogonal_complementᗮ ∧ P.d_minus s = a ∧ probability_x n 0 (P.N - P.h) s = s ∧ probability_x n k (P.N + P.h) s = s := by
  obtain ⟨integrable_fderiv_smul, -, -, -, -, -, hm, -, h_integrability, -, one_point_to_flag, -⟩ := G_i_w_is_eval S P conditional_select.1
  obtain ⟨-, -, m1, -, -, -, -, rho_inv_mul_eq_one, -⟩ := term_mul S P conditional_select r b fb
  unfold weight_data at h_integrability one_point_to_flag
  have nm : P.N ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (Set.mem_insert _ _)
  have scalar_mul_filtration_step : ∀ j, ∀ y ∈ P.adjoin_algebraic_of_algebraically_independent, ∀ u ∈ P.joint_orthogonal_complementᗮ, (probability_x n j y).completion u ∈ P.joint_orthogonal_complementᗮ := fun j y hy u hu => (rho_inv_mul_eq_one _).2.2.1 (by
    rw [(m1 (probability_x n j y) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (Polynomial.aeval_mem_adjoin_singleton ℂ y))).2 u, (rho_inv_mul_eq_one u).2.2.2 hu,
      Matrix.mulVec_zero])
  have poly_range_in_domain : ∀ j (y : S →L[ℂ] S), probability_x n j (to_end y) = to_end (probability_x n j y) := fun j y => Polynomial.aeval_algHom_apply continuous_linear_map_to_module_end y _
  have h_spec_map_eq : weight_data (to_end (P.N - P.h)) P.d_minus (-2) := by
    show (to_end P.N - to_end P.h) * P.d_minus - P.d_minus * (to_end P.N - to_end P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, h_integrability, one_point_to_flag, ← sub_smul]
    norm_num
  have h_spec_map_eq_2 : to_end (P.N + P.h) * P.d_minus = P.d_minus * to_end (P.N + P.h) := sub_eq_zero.1 (by
    show (to_end P.N + to_end P.h) * P.d_minus - P.d_minus * (to_end P.N + to_end P.h) = _
    rw [add_mul, mul_add, add_sub_add_comm, h_integrability, one_point_to_flag, ← add_smul, neg_add_cancel, zero_smul])
  have is_nodal_root_2 : is_nodal_root n (to_end (P.N - P.h)) := (Polynomial.aeval_algHom_apply continuous_linear_map_to_module_end (P.N - P.h) _).trans ((congrArg continuous_linear_map_to_module_end bound_q_P).trans (map_zero _))
  have A_j_is_valid_bound : ∀ s, probability_x n 1 (P.N - P.h) (P.d_minus s) = P.d_minus (probability_x n 0 (P.N - P.h) s) := fun s => by
    have := (((pl _ n _).2.2.1 is_nodal_root_2).2.2.2.2.2.2.1 _ h_spec_map_eq).2.1 0
    rw [poly_range_in_domain, poly_range_in_domain] at this
    exact LinearMap.congr_fun this s
  have le_power_sum_bound : ∀ s, probability_x n k (P.N + P.h) (P.d_minus s) = P.d_minus (probability_x n k (P.N + P.h) s) := fun s => by
    have := ((pl _ n _).1 _ _ h_spec_map_eq_2).1 k
    rw [poly_range_in_domain] at this
    exact LinearMap.congr_fun this s
  have lie_subalgebra_construction : Commute P.N P.h := conditional_select.1.sl.commutator_eq_h ▸ (conditional_select.1.commute_p_n_p_l.mul_right conditional_select.1.commute_p_lambda).sub_right (conditional_select.1.commute_p_lambda.mul_right conditional_select.1.commute_p_n_p_l)
  have a_anticommutes_with_b : Commute (P.N + P.h) (P.N - P.h) := ((Commute.refl _).sub_right lie_subalgebra_construction).add_left (lie_subalgebra_construction.symm.sub_right (Commute.refl _))
  have cm := ((pl _ n _).1 _ _ (((pl _ n _).1 _ _ a_anticommutes_with_b.eq).1 k).symm).1 0
  have iA := (((pl _ n _).2.2.1 bound_q_P).1 0 0).trans (if_pos rfl)
  have identity_in_set := (((pl _ n _).2.2.1 block_count_with_ceil).1 k k).trans (if_pos rfl)
  obtain ⟨u, hu, s, s1, s2⟩ := transition_matrix_entry S P conditional_select a ha (P.d_minus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) (.tail _ (.tail _ (.head _))) fun s => by
    rw [Completion.inner_coe]
    exact (integrable_fderiv_smul.adj.symm s a).trans (by rw [h0, inner_zero_right])
  obtain ⟨t, t1, t2⟩ := reg ((probability_x n 0 (P.N - P.h)).completion u) ⟨fun j => probability_x n 0 (P.N - P.h) (s j),
    (((probability_x n 0 (P.N - P.h)).completion.continuous.tendsto u).comp s1).congr fun j => aeval_comp_C_eq_algebraMap _ _, by
      have := ((probability_x n 1 (P.N - P.h)).completion.continuous.tendsto _).comp s2
      rw [aeval_comp_C_eq_algebraMap, h1] at this
      exact this.congr fun j => (aeval_comp_C_eq_algebraMap _ _).trans (congrArg _ (A_j_is_valid_bound _))⟩ (by rw [← mu_smul, iA])
  have bound_on_bind_one_pow_height_bound_parameters : probability_x n 0 (P.N - P.h) t = t := Completion.coe_injective S (by rw [← aeval_comp_C_eq_algebraMap, t1, ← mu_smul, iA])
  refine ⟨probability_x n k (P.N + P.h) t, ?_, by rw [← le_power_sum_bound, t2, h2], ?_, ContinuousLinearMap.ext_iff.1 identity_in_set t⟩
  · rw [← aeval_comp_C_eq_algebraMap, t1]
    exact scalar_mul_filtration_step _ _ (add_mem nm hm) _ (scalar_mul_filtration_step _ _ (sub_mem nm hm) _ hu)
  · exact (ContinuousLinearMap.ext_iff.1 cm t).trans (congrArg (fun v => probability_x n k (P.N + P.h) v) bound_on_bind_one_pow_height_bound_parameters)
end iterated_tower_bounds

theorem composition_theorem_ax_cost_function : full_hypotheses → analytic_extension_into_cone → orthogonal_complement_density := by
  intro H reg n V _ _ _ G Z K k a ha ty loc
  obtain ⟨one_le_I1, -, -, -, -, -, one_le_two_pow_nat, -, one_le_Co_choice_cardinality_bounds_2⟩ := H.operator_lift_algebra n V G Z K
  obtain ⟨g1, g2, eta2_over_eta3_cubed, -⟩ := H.derivation_commutator_bounds n V G
  obtain ⟨conditional_select, b, fb⟩ := (H.ideal_witness_finite_set_property n V G Z).2 K
  have linear_factor_bound_expression_positivity : K.commutes_with_family K.P.N fun _ => G.N := one_le_I1 _ ((H.ring_hom_valuation_descend n V G Z).2.2.2.1 _ (.head _))
  have recursive_sequence_def : K.commutes_with_family K.P.h fun _ => G.h := one_le_I1 _ ((H.ring_hom_valuation_descend n V G Z).2.2.2.1 _ (.tail _ (.head _)))
  have A_monotone_in_k_bounded_matrix_rational_approximation : K.commutes_with_family (K.P.N - K.P.h) fun _ => G.N - G.h := fun s x => by
    rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, linear_factor_bound_expression_positivity, recursive_sequence_def, ContinuousLinearMap.sub_apply]
  have mem_bot_filter : K.commutes_with_family (K.P.N + K.P.h) fun _ => G.N + G.h := fun s x => by
    rw [ContinuousLinearMap.add_apply, map_add, Pi.add_apply, linear_factor_bound_expression_positivity, recursive_sequence_def, ContinuousLinearMap.add_apply]
  have subring_of_pairs : ∀ X (T : V →L[ℂ] V), K.commutes_with_family X (fun _ => T) → is_nodal_root n T → is_nodal_root n X := fun X T h g =>
    ContinuousLinearMap.ext fun s => K.inj (funext fun x => (one_le_two_pow_nat _ _ _ h s x).trans
      ((ContinuousLinearMap.ext_iff.1 g _).trans (congrFun (map_zero K.ι) x).symm))
  have h1 : probability_x n 1 (K.P.N - K.P.h) a = a := K.inj (funext fun x => (one_le_two_pow_nat _ _ _ A_monotone_in_k_bounded_matrix_rational_approximation a x).trans (ty x).1)
  have h0 : K.P.d_minus a = 0 := K.inj (funext fun x => by
    obtain ⟨c, f, hc, hx, ev⟩ := loc x
    have e : fderiv ℝ (G.b_evaluation f) (c x) = fderiv ℝ (G.rep (K.ι a) c) (c x) := EventuallyEq.fderiv_eq (ev.mono fun y h => h.2.2)
    have z := (H.weighted_finsupp_sum_def n V G f _ ev.self_of_nhds.1).2.2.2.1
    have e' : G.b_evaluation (G.rep (K.ι a) c) (c x) = G.b_evaluation (G.b_evaluation f) (c x) := Finset.sum_congr rfl fun j _ => by rw [power_basis_from_adjoin, power_basis_from_adjoin, e]
    rw [(((H.D2 n V G Z).1 (K.ι (K.P.d_minus a)) x).2 c ((H.D1 n Z).1 c hc).1 hx).1, (one_le_Co_choice_cardinality_bounds_2 c a hc _ (c.map_source hx)).1, e', z, map_zero, map_zero]
    rfl)
  obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := iterated_tower_bounds.index_type_constructor H.A1 H.symmetry_condition H.completion_graph_closure H.polynomial_structure_invariance K.P conditional_select fb (subring_of_pairs _ _ A_monotone_in_k_bounded_matrix_rational_approximation g1) (subring_of_pairs _ _ mem_bot_filter g2) ha h0 h1
    (K.inj (funext fun x => (one_le_two_pow_nat _ _ _ mem_bot_filter a x).trans (ty x).2)) fun u l p => reg n V G Z K u a l p h1 loc
  exact ⟨s, s1, s2, fun x => ⟨(eta2_over_eta3_cubed _).1 ((one_le_two_pow_nat _ _ _ A_monotone_in_k_bounded_matrix_rational_approximation s x).symm.trans (congrFun (congrArg K.ι main_theorem_chain_2_main_implication_chains) x)),
    (one_le_two_pow_nat _ _ _ mem_bot_filter s x).symm.trans (congrFun (congrArg K.ι main_theorem_chain_3_main_implication_chains) x)⟩⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic

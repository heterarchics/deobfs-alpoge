import Proofs.weight_space_subalgebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module NumberField
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation central_element_commutation_transfer_structure_congruence)
open almost_complex_lattice_automorphic.LT.A.K (height_growth_structure eigenvector_in_weight_space connected_group_induction ad_exp_submonoid_monotone gv_minus_v_in_submodule adjoin_transitive)
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
open Algebra (adjoin)
section
variable {F : Type} [Field F] [NumberField F] {D₀ D : data_bundle_almost_complex_lattice_automorphic} {l : ℕ} [Fact l.Prime] {ι : compatible_embedding_structure D₀ D} {ω : F →+* sq_matrix D.n ℚ} {e : sq_matrix D₀.n F}
  {P : algebraic_structure_data_centralizer_adjoin_approximation D₀.n D.n F} {i : F →+* def_null_condition l} {ε T : sq_matrix D.n ℚ_[l]} {T₀ : sq_matrix D₀.n (def_null_condition l)} {𝔩 : is_symplectic_form D₀.n ℚ_[l]} (h : e7_structure ι ω e P) (t : shift_le_x P i ε)
include h t
theorem e7_structure.block_to_move_alt (u : IsUnit T) (u' : T ∈ height_inv_real_le_two D.L ℚ_[l]) (q : ∀ b, conditional_select P i (T *ᵥ b) = T₀ *ᵥ conditional_select P i b)
    (k : ∀ v ∈ span_eps_image (e.map i) 𝔩, T₀ *ᵥ v ∈ span_eps_image (e.map i) 𝔩) (n : ¬ ∀ v, (T₀ - 1) *ᵥ e.map i *ᵥ v ∈ top_divides_y0 D₀.L (span_eps_image (e.map i) 𝔩)) {𝔥}
    (d : 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ W.commutant_of_lie_element D, ∃ a ∈ 𝔩, b = ε *ᵥ theta_linear_map ω *ᵥ mod_p_map ι *ᵥ a}) :
    𝔥.map T.mulVecLin = 𝔥 ∧ ∃ a, T *ᵥ a - a ∉ top_divides_y0 D.L 𝔥 := by
  have ind : ∀ V : is_symplectic_form D.n ℚ_[l], (∀ f, ∀ a ∈ 𝔩, ε *ᵥ map_int_poly_to_rat _ (ω f) *ᵥ map_int_poly_to_rat _ ι *ᵥ a ∈ V) → 𝔥 ≤ V := fun V p => d.trans_le
    (Submodule.span_le.2 fun _ ⟨X, c, a, m, r⟩ => (h.exists_commute.ge c).elim fun f s => by rw [r, ← s]; exact p f a m)
  have mem : ∀ f, ∀ a ∈ 𝔩, ε *ᵥ map_int_poly_to_rat _ (ω f) *ᵥ map_int_poly_to_rat _ ι *ᵥ a ∈ 𝔥 := fun f a m =>
    d.ge (Submodule.subset_span ⟨_, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (h.gamma_bound_to_self_bound f), a, m, rfl⟩)
  have sp : Submodule.span (def_null_condition l) (conditional_select P i '' (𝔥 : Set _)) = span_eps_image (e.map i) 𝔩 := le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2
    (ind (((span_eps_image (e.map i) 𝔩).restrictScalars ℚ_[l]).comap (conditional_select P i)) fun f a m => by
      rw [Submodule.mem_comap, t.span_implies, h.proj_omega_action, h.iInf_mem_x]
      exact (span_eps_image (e.map i) 𝔩).smul_mem _ (scaled_vector_in_span_e7_padic_matrix_and_dense_action m)))) (span_bound_via_scaled_vectors fun a m => Submodule.subset_span ⟨_, mem 1 a m, by
        rw [t.span_implies, h.proj_omega_action, h.iInf_mem_x, map_one, one_smul]⟩)
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 u) 𝔥).finrank_eq.symm,
    not_forall.1 fun z => n (h.top (N := (top_divides_y0 D₀.L (span_eps_image (e.map i) 𝔩)).comap (T₀ - 1).mulVecLin) fun b => ?_)⟩
  · rintro _ ⟨b, m, rfl⟩
    have := h.mem_open_map_mul (V := 𝔥) (b := T *ᵥ b) t (fun f => ind (𝔥.comap (map_int_poly_to_rat _ (ω f)).mulVecLin) fun f' a m => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, centralizer_elements_commute_under_action D.mem (rational_centralizer_maps_to_R (h.gamma_bound_to_self_bound f)) t.c, ← mulVec_mulVec,
        mulVec_mulVec _ (map_int_poly_to_rat _ (ω f)), ← matrix_map_rat_cast_mul, ← map_mul]
      exact mem _ a m) (by rw [q, sp]; exact k _ (sp.le (Submodule.subset_span ⟨b, m, rfl⟩)))
    rwa [mulVec_mulVec, ← mem_congruent_subgroup_iff_approx.1 u' ε t.c, ← mulVec_mulVec, (idempotent_range_iff_fixed t.id).1 (ind _ (fun _ _ _ => LinearMap.mem_range_self ε.mulVecLin _) m)] at this
  · have := h.fiber_norm_scaling (i := i) (z b)
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec]
    rwa [sp, map_sub, q] at this
theorem e7_structure.c_vertex_element {a b : vec_2 D.n ℚ_[l]} {witness_lie h_vertex} (u : ε *ᵥ b = b) (m : conditional_select P i b ∈ witness_lie ⊔ ⨆ j > 0, wt D₀.L (conditional_select P i a) j)
    (p : witness_lie ≤ wt D₀.L (conditional_select P i a) 0) (q : witness_lie ≤ top_divides_y0 D₀.L h_vertex) : b ∈ wt D.L a 0 ⊓ top_divides_y0 D.L (LinearMap.range ε.mulVecLin ⊓
      (h_vertex.restrictScalars ℚ_[l]).comap (conditional_select P i)) ⊔ ⨆ j > 0, wt D.L a j := by
  obtain ⟨c, c1, n, n1, r⟩ := Submodule.mem_sup.1 m
  obtain ⟨c', c2, n', shift_two, r'⟩ := Submodule.mem_sup.1 (connected_group_induction (wt D.L a 0 ⊔ height_growth_structure D.L a (· > 0)) (fun j ring_int_embedding v z => ring_int_embedding.eq_or_lt.elim
    (fun s => Submodule.mem_sup_left (End.mem_eigenspace_iff.2 (s ▸ z))) fun s => Submodule.mem_sup_right (eigenvector_in_weight_space s z))
    (h.membership_transfer_via_isomorphism (p := (0 ≤ ·)) t u (r ▸ add_mem (LT.A.K.ext_implies_group_action_axioms le_rfl (char_zero_cancellation.1 (p c1))) (ad_exp_submonoid_monotone (p := (· > 0)) (fun _ => le_of_lt) n1))))
  have z : conditional_select P i c' - c = 0 := zero_and_positive_weight_intersection_trivial (sub_mem (char_zero_cancellation.2 (by rw [← h.commutator_x, char_zero_cancellation.1 c2, map_zero])) (p c1)) (by
    rw [show conditional_select P i c' - c = n - conditional_select P i n' by rw [sub_eq_sub_iff_add_eq_add, ← map_add, r', ← r, add_comm]]
    exact sub_mem n1 (h.weight_space_preserved_by_projection shift_two))
  refine Submodule.mem_sup.2 ⟨c', ⟨c2, predicate_iff.2 fun v w => ⟨(idempotent_range_iff_fixed t.id).2 (by rw [ad_commutes_with_embed t.c, (idempotent_range_iff_fixed t.id).1 w.1]), ?_⟩⟩, n', shift_two, r'⟩
  show conditional_select P i _ ∈ h_vertex
  rw [h.commutator_x, sub_eq_zero.1 z]
  exact predicate_iff.1 (q c1) _ w.2
end

set_option maxHeartbeats 1000000 in
theorem unit_avoidance_subset (ul : commutativity_condition) (computable_pred_nat_le_computable_function_closure_5 : idempotent_integrality_condition) (padic_dense_action : filtration_decomposition_property_e7_padic_matrix_and_dense_action) (h_separable_adjoin : separable_adjoin_finite_order) (dim_implies_structural_property : transfer_bounded_covering) (re : unitary_finite_order_is_real) (pair_action_identity : bounded_set_finiteness) (poly_size_bound : central_element_commutation_transfer_structure_congruence) (S : zeta_measure_structure) : jet_extension_local S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st ε₀ w_exists a h₀ witness_lie pr h_extended_model_2 I ⟨a0, a1⟩ nz ne p_adic_prime_nonzero n0 hl ⟨x₀, ⟨h_pow_mem_span, xa⟩, iterate_99, h_vertex, s1, s2, Z₀, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩
  classical
  have c := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 pr.2.1
  have kw := construction_yields_lie_element st
  have lw := centralizer_iff_padic_condition.1 (construction_yields poly_size_bound st)
  have alpha_mul_w_zero := lie_element_map_ring_hom (ack_monotone_add l) kw.1
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, w_fn⟩ := stability_inverse alpha_mul_w_zero
  obtain ⟨alg_independent_y, -, embed_single_coord, matrix_entry_bound_conjTranspose⟩ := st.pt
  obtain ⟨T, T1, iterated_tower_bounds, irreducible_triple_structure, diophantine_approximation_and_covering, T5⟩ := h_separable_adjoin _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 _ x₀ h_pow_mem_span hl.tor.1 xa iterate_99
  obtain ⟨h₁, g1, g2, s, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := padic_dense_action _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2
  have a2 := ad_span_mem_subalgebra (inverse_map_in_span_of_torsion c matrix_entry_bound_conjTranspose kw.1 a1)
  have span_of_algebra_map_image := centralizer_map_ring_hom (ack_monotone_add l) lw
  generalize hW : W.map (ack_monotone_add l) = growth_condition_siegel_parabolic_covering at alpha_mul_w_zero i_two_ge_one inv_gamma_mul_eq_one w_fn a2 span_of_algebra_map_image
  generalize growth_condition_siegel_parabolic_covering⁻¹ = index_data_spec at i_two_ge_one inv_gamma_mul_eq_one w_fn a2
  have matrix_conjugate : ∀ M ∈ adjoin (def_null_condition l) {ad D₀.L _ a}, index_data_spec * M * growth_condition_siegel_parabolic_covering ∈ commuting_subalgebra_def (def_null_condition l) 𝔱 := fun M m =>
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (parabolic_automorphism_structure.ad_linear_expansion w_fn.2 inv_gamma_mul_eq_one a ▸ a2)) (conjugate_adjoin_membership inv_gamma_mul_eq_one m)
  have f_i_nonzero : ∀ v, ad D₀.L _ x₀ *ᵥ v = 0 → T *ᵥ v = v := fun v z => diophantine_approximation_and_covering v (gv_minus_v_in_submodule.2 (LT.A.K.ext_implies_group_action_axioms trivial z))
  obtain ⟨N, triangular_action_conditions, fin_to_adjoin⟩ := isOfFinOrder_iff_pow_eq_one.1 irreducible_triple_structure
  have eta_T_extended : (index_data_spec * T * growth_condition_siegel_parabolic_covering) ^ N = 1 := by rw [p_adic_complete_regular.conjugate_power_identity_adic_approximation_submonoids inv_gamma_mul_eq_one i_two_ge_one, fin_to_adjoin, mul_one, inv_gamma_mul_eq_one]
  have ta : Lie.is_good_transform D₀.L (index_data_spec * T * growth_condition_siegel_parabolic_covering) := (nilpotent_ad_submonoid D₀.L).mul_mem ((nilpotent_ad_submonoid D₀.L).mul_mem w_fn iterated_tower_bounds) alpha_mul_w_zero
  have drop_prefix_x : index_data_spec * T * growth_condition_siegel_parabolic_covering ∈ height_inv_real_le_two D₀.L (def_null_condition l) :=
    mul_mem (mul_mem (congruent_subgroup_inv_closed span_of_algebra_map_image i_two_ge_one) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (ad_map_in_centralizer x₀)) T1)) span_of_algebra_map_image
  have list_to_fin_function : ∀ b ∈ 𝔱, (index_data_spec * T * growth_condition_siegel_parabolic_covering) *ᵥ p_adic_val _ b = p_adic_val _ b := fun b m => by
    have z : ad D₀.L _ (index_data_spec *ᵥ x₀) *ᵥ p_adic_val _ b = 0 := ad_trivial_kernel D₀.mem (by
      rw [ad_antisymmetry_lie_algebra_adjoint_properties, parabolic_automorphism_structure.ad_linear_expansion w_fn.2 inv_gamma_mul_eq_one, (subalgebra_elements_commute matrix_entry_bound_conjTranspose (matrix_conjugate _ xa) (ad_span_mem_subalgebra (Submodule.subset_span ⟨b, m, rfl⟩))).eq, sub_self])
    rw [← mulVec_mulVec, ← mulVec_mulVec, f_i_nonzero, mulVec_mulVec, inv_gamma_mul_eq_one, one_mulVec]
    rw [← one_mulVec x₀, ← i_two_ge_one, ← mulVec_mulVec, ← parabolic_automorphism_structure.commutator_x alpha_mul_w_zero.2, z, mulVec_zero]
  obtain ⟨L, _, _, _, j, hj⟩ := dim_implies_structural_property l (Finset.image₂ (fun M (q : _ × _) => M q.1 q.2) ({index_data_spec * T * growth_condition_siegel_parabolic_covering, ε₀} : Finset (sq_matrix _ _)) Finset.univ)
    fun τ _ m => by
      obtain ⟨M, u, q, -, rfl⟩ := Finset.mem_image₂.1 m
      rcases Finset.mem_insert.1 u with rfl | m
      · exact star_self_adjoint_finite_order re embed_single_coord matrix_entry_bound_conjTranspose (matrix_conjugate _ (adjoin_transitive xa T1)) ta (isOfFinOrder_iff_pow_eq_one.2 ⟨N, triangular_action_conditions, eta_T_extended⟩) τ _ _
      · exact Finset.mem_singleton.1 m ▸ star_idempotent_self_adjoint re c pr.1 τ _ _
  obtain ⟨F, _, p_lifts_to_ring, j', j'', tr, pair_element, sp, bounded_of_succ, sub⟩ := pair_action_identity l L j
    (Finset.image₂ (fun w k => w k) (insert h₀ (insert Z₀ (insert h₁ s))) Finset.univ)
  have downward_map : ∀ M ∈ ({index_data_spec * T * growth_condition_siegel_parabolic_covering, ε₀} : Finset (sq_matrix _ _)), ∃ M' : sq_matrix D₀.n F, M'.map j' = M ∧ M'.map j'' = M := fun M m => by
    choose f q using fun a b => hj (Finset.mem_image₂_of_mem m (Finset.mem_univ (a, b)))
    exact ⟨Matrix.of fun a b => IntermediateField.inclusion p_lifts_to_ring (f a b), Matrix.ext fun a b => (pair_element _).1.trans (q a b),
      Matrix.ext fun a b => (pair_element _).2.trans (q a b)⟩
  obtain ⟨q_parameter, t1, t2⟩ := downward_map _ (Finset.mem_insert_self _ _)
  obtain ⟨e, rfl, e2⟩ := downward_map ε₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have inj : ∀ {A B : sq_matrix D₀.n F}, A.map j' = B.map j' → A = B := fun q => Matrix.map_injective j'.injective q
  have e0 : e ≠ 0 := fun z => pr.2.2.1.1 (by simp [z])
  obtain ⟨D, ι, ω, P, h⟩ : ∃ D ι ω P, e7_structure (D := D) ι ω e P := e7_existence (implies_e7_padic_matrix_and_dense_action_3 st.exists_decomposition.2.1) (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun z => inj (by
      rw [Matrix.map_mul, Matrix.map_mul, map_ad_map, pr.2.1])) (inj (Matrix.map_mul.trans pr.1)) e0 fun X q => by
    obtain ⟨z, r⟩ := idempotent_times_element_is_scalar_multiple D₀.mem c pr.1 pr.2.2 (central_element_map_field_hom j' q)
    rw [centralizer_elements_commute_under_action D₀.mem c (central_element_map_field_hom j' q), ← Matrix.map_mul] at r
    obtain ⟨a, u⟩ := Function.ne_iff.1 e0
    obtain ⟨b, u : e a b ≠ 0⟩ := Function.ne_iff.1 u
    refine ⟨(X * e) a b / e a b, inj (r.trans (Matrix.ext fun a' b' => Eq.trans ?_ (map_mul j' _ _).symm))⟩
    rw [map_div₀, show j' ((X * e) a b) = z * j' (e a b) from congrFun₂ r a b, mul_div_cancel_right₀ _ ((map_ne_zero j').2 u)]
    rfl
  obtain ⟨ε, cross_term_hyp⟩ := h.existence_of_valid_Q_relation_factorization_and_transfer_2 j'
  obtain ⟨ε', h_epsilon_3⟩ := h.existence_of_valid_Q_relation_factorization_and_transfer_2 j''
  have pl := h.filter_add_step computable_pred_nat_le_computable_function_closure_5 cross_term_hyp pr.2.2
  obtain ⟨X, quarter_min⟩ := h.quarter_min
  obtain ⟨block_embed⟩ := existence_of_transfer_data quarter_min h.scaled_sum_in_span
  obtain ⟨t, q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ : ∃ t, P * map_int_poly_to_rat F t = q_parameter * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ height_inv_real_le_two D.L ℚ ∧ ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b :=
    h.jet_extension_exists (inj (by rw [Matrix.map_mul, Matrix.map_mul, t1, mem_congruent_subgroup_iff_approx.1 drop_prefix_x _ c])) (transfer_structure_congruence.eigenvalue_polynomial_evaluation.ad_intertwining_map j' (t1 ▸ ta.2))
      (isOfFinOrder_iff_pow_eq_one.2 ⟨N, triangular_action_conditions, inj (((map_pow j'.mapMatrix q_parameter N).trans ((congrArg (· ^ N) t1).trans eta_T_extended)).trans
        (map_one j'.mapMatrix).symm)⟩) embed_single_coord fun b m => j'.injective.comp_left (show j' ∘ _ = j' ∘ _ by rw [ring_hom_map_matVec_mul, t1, vector_map_field_hom, list_to_fin_function b m])
  have h_pi_factor_eq := block_embed.ex_preserves_padic lw kw
  obtain ⟨iterate_three_eq_compose, -, h_stability_inverse⟩ := stability_inverse h_pi_factor_eq.1
  have h_lattice_le_t : block_embed.ex _ W * theta_linear_map t * (block_embed.ex _ W)⁻¹ ∈ height_inv_real_le_two D.L ℚ_[l] := mul_mem (mul_mem (block_embed.ex_in_integral_set lw) (centralizer_scalar_extension ev_negation_identity)) (congruent_subgroup_inv_closed (block_embed.ex_in_integral_set lw) iterate_three_eq_compose)
  have prime_ideal : ∀ i : F →+* def_null_condition l, q_parameter.map i = index_data_spec * T * growth_condition_siegel_parabolic_covering → ∀ b, conditional_select P i ((block_embed.ex _ W * theta_linear_map t * (block_embed.ex _ W)⁻¹) *ᵥ b) = T *ᵥ conditional_select P i b :=
    fun i r b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h.computable_pred_exists_mem_list_computable_function_closure_5 block_embed lw, show theta_linear_map t = map_int_poly_to_rat _ t from rfl, h.pm, q, Matrix.map_mul, ← mulVec_mulVec, ← restricted_map_evaluation, r,
        ← mulVec_mulVec, ← hW, ← h.computable_pred_exists_mem_list_computable_function_closure_5 block_embed lw, hW, mulVec_mulVec b, iterate_three_eq_compose, one_mulVec, mulVec_mulVec, ← mul_assoc, i_two_ge_one, one_mul]
  have p_lifts_to_ring : ∀ w ∈ insert h₀ (insert Z₀ (insert h₁ s)), w ∈ I → ∃ b, ε *ᵥ b = b ∧ conditional_select P j' b = w := fun w m u =>
    h.lift cross_term_hyp (fun k => sp _ (Finset.mem_image₂_of_mem m (Finset.mem_univ k))) ((idempotent_range_iff_fixed pr.1).1 u)
  obtain ⟨h', h1, rfl⟩ := p_lifts_to_ring h₀ (by simp) hl.to_onnf_abbrev.1
  obtain ⟨Z, bounded_height_and_index, rfl⟩ := p_lifts_to_ring Z₀ (by simp) (s1 integer_matrix_one).1
  refine ⟨D, ι, ε, t, block_embed.ex _ W, _, LinearMap.range ε.mulVecLin ⊓ (h_vertex.restrictScalars ℚ_[l]).comap (conditional_select P j'), h', Z,
    ⟨⟨h.submatrix_2, h.quarter_min, pl, h.scaled_sum_in_span⟩, ⟨q_bracket_bound, pm_identity, centralizer_iff_padic_condition.2 (centralizer_scalar_extension ev_negation_identity), four_arg_typed_product, h_pi_factor_eq, centralizer_iff_padic_condition.2 (block_embed.ex_in_integral_set lw), block_embed.ex_right_commutes_with lw⟩, ⟨⟨ε', h.filter_add_step computable_pred_nat_le_computable_function_closure_5 h_epsilon_3
      (e2 ▸ pr.2.2), ?_, rfl⟩, ?_⟩, h.invariant_fixed_under cross_term_hyp h1 hl.to_onnf_abbrev.2.1, ?_, ⟨⟨Z, bounded_height_and_index⟩, integer_matrix_one⟩, fun z => total_scale (by rw [z, map_zero]), h.multiplicative_map_preserves_nilpotent cross_term_hyp bounded_height_and_index power_p_minus_one_in_closure,
      fun b m => ?_⟩, ?_, fun M m m' α u => ?_⟩
  · rw [centralizer_elements_commute_under_action D.mem cross_term_hyp.c h_epsilon_3.c]
    exact ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans (((h_epsilon_3.ker _).1 (h.multidim_character_sum cross_term_hyp bounded_of_succ b)).trans (zero_mulVec b).symm)
  · refine h.block_to_move_alt h_epsilon_3 ((h_pi_factor_eq.1.1.mul (pm_identity.isUnit.map (p_adic_complete_regular.le_pow_base_bound ℚ_[l]))).mul h_stability_inverse.1) h_lattice_le_t (prime_ideal _ t2) ?_ ?_ rfl <;> rw [e2]
    · exact LT.A.K.lift_matrix_invariance (adjoin_transitive xa T1) (predicate_iff.1 (n0 a0))
    · refine fun z => ne (stabilizer_forces_range_equality c pr.1 pr.2.2 nz (span_bound_via_scaled_vectors fun _ _ => ⟨_, rfl⟩) fun v => T5 _ stabilizer_is_lie_subalgebra (fun v => ?_) ⟨v, rfl⟩)
      have := f_i_nonzero (v - e.map j' *ᵥ v) (by rw [mulVec_sub, ← central_element_adjoint_shift c, (idempotent_range_iff_fixed pr.1).1 h_pow_mem_span, sub_self])
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
      simpa only [this, sub_mulVec, one_mulVec] using z v
  · have f : ∀ b, ε *ᵥ b = b → T *ᵥ conditional_select P j' b = conditional_select P j' b → (block_embed.ex _ W * theta_linear_map t * (block_embed.ex _ W)⁻¹) *ᵥ b = b := fun b u r =>
      cross_term_hyp.inj (by rw [mulVec_mulVec, ← mem_congruent_subgroup_iff_approx.1 h_lattice_le_t _ cross_term_hyp.c, ← mulVec_mulVec, u]) u ((prime_ideal _ t1 b).trans r)
    rintro b (rfl | m)
    · exact ⟨h1, f _ h1 (f_i_nonzero _ (LT.A.K.ad_orthogonal_symmetric (char_zero_cancellation.1 (hl.to_onnf_abbrev.2.2.1 ((hl.tor.2.1 x₀).1 ⟨h_pow_mem_span, xa⟩).1).2)))⟩
    · exact ⟨(idempotent_range_iff_fixed cross_term_hyp.id).1 m.1, f _ ((idempotent_range_iff_fixed cross_term_hyp.id).1 m.1) (diophantine_approximation_and_covering _ (s1 m.2).2)⟩
  · refine h.c_vertex_element cross_term_hyp (by rw [mulVec_mulVec, cross_term_hyp.id]) ?_ (hl.to_onnf_abbrev.2.2.1.trans inf_le_right) s2
    rw [cross_term_hyp.span_implies, show mod_p_map ι = map_int_poly_to_rat _ ι from rfl, h.iInf_mem_x]
    exact hl.le.1 (p_adic_prime_nonzero (scaled_vector_in_span_e7_padic_matrix_and_dense_action m))
  · exact h.M_of cross_term_hyp g2 (fun w m => p_lifts_to_ring w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.2 m)))
      (m.elim (· ▸ g1) fun m => (eta2_over_eta3_cubed w m).1)) (fun a m => (eta2_over_eta3_cubed a m).2) analytic_zeta_polynomial_dependence_result
  · obtain ⟨g, rfl⟩ := adic_norm_subgroup_structure.mk ⟨m', pl, ul D l M Fact.out m m'⟩ u
    rw [matrix_product_composition_filtered_ring_approximation]
    exact adic_norm_subgroup_structure.scalar_action_preserves_property g (h.gen ul cross_term_hyp pl sub alg_independent_y.1 (st.exists_decomposition.2.2.1 ▸ st.exists_decomposition.1.1) m m')
end almost_complex_lattice_automorphic.E7

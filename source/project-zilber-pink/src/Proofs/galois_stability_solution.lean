import Proofs.eigenvector_intertwining
import Proofs.algebra_pairing_rational_transfer
import Proofs.annihilator_pairing_span
import Proofs.congruence_subgroup_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.linear_embedding_extension
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q Filter Topology
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open Lie (is_good_transform)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : approx_condition_A} {E : period_domain_seminorm_axiom_bundle s D} {q c : sq_matrix s.s.N ℂ} {x y : vec_2 D.n ℝ} {Z a z : vec_2 s.s.N ℂ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l}
  {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ} {N M : ℕ} {θ : sq_matrix D.n ℚ} {K : IntermediateField ℚ ℂ} {g : matrix_degree_bounded.tale_data_structure C s.s K N} {ξ : g.R →+* ℂ}
  {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}

theorem fixed_field_membership (f : FiniteDimensional ℚ K) (on : g.is_pull_family ξ y E) (h : ∀ r, σ (ξ r) = ξ r) : ∀ b ∈ K, σ b = b := fun b m => by
  have : NumberField K := ⟨⟩
  obtain ⟨p, r, -, e⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨b, m⟩ : K)
  have k := (g.all ξ).1 ⟨y, E, on⟩
  rw [show b = ξ (g.o p) / ξ (g.o r) by rw [k, k]; exact congrArg Subtype.val e.symm, map_div₀, h, h]
theorem fixed_element_existence (on : g.is_pull_family ξ y E) (h : ∀ r, σ (ξ r) = ξ r) (e : σ (C.ζ 3) = C.ζ 3) : ∃ u, C.is_Galois_equivariant_pair σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl e).imp_left (· y (implies_frame_at_zero on).1)
  obtain ⟨one_le_y_x, x1, r, height_zero_real, k⟩ := k y x u m c
  have n := (theta_nonvanishing_and_ratio on).1
  have n' := mul_ne_zero height_zero_real (σ.map_ne_zero_iff.2 n)
  obtain ⟨γ, l, rfl⟩ := ((card_le_two_pow_T C).sep x x1 y one_le_y_x).1 ⟨_, div_ne_zero n n', funext fun b => by
    rw [k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← (g.fr _ _ _ on).2.2.1 b, map_mul, h, mul_left_comm r,
      mul_left_comm, div_mul_cancel₀ _ n']⟩
  exact ⟨_, ((transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) σ _ x u m).2.2.1 γ l).1⟩
theorem scaling_invariance_of_relation {w} (a : is_good_transform s.H.L q) (f : strict_weight_vanishing s.H s.μ q) (h : structure_factorization_bound s (q * E) (q *ᵥ Z) w) : structure_factorization_bound s E Z w := by
  refine ⟨a.1.mul_left_cancel (((show SemiconjBy _ _ _ from a.2 Z).pow_right 3).eq.trans (by rw [h.1, zero_mul, mul_zero])),
    h.2.mono fun z p => neg_Z_equiv.1 ?_⟩
  have := Lie_mul_stability (neg_Z_equiv.2 p) (action_inverse_id (property_z_monotone_in_R a)).1 (product_inverse_in_S f (bounded_det_F (property_z_monotone_in_R a)))
  rwa [← mulVec_smul, ← mulVec_neg, ← Matrix.mul_assoc _ q, show ex s.H _ * q = q * ex s.H (-(z • Z)) by
    rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two, ← mul_assoc, a.2,
      mul_assoc _ q, a.2, mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det_F (property_z_monotone_in_R a))] at this
theorem composition_with_automorphism_preserves_relation (σ : ℂ ≃+* ℂ) (h : main_arithmetic_geometry_results s.H s.μ Λ Z) : main_arithmetic_geometry_results s.H s.μ Λ (σ ∘ Z) := fun i e => h i (σ.map_ne_zero_iff.1 e)
theorem automorphism_composition_preserves_property (σ : ℂ ≃+* ℂ) (h : topologically_nilpotent_approx s Λ a) : topologically_nilpotent_approx s Λ (σ ∘ a) := fun Z l i w e => h _ (composition_with_automorphism_preserves_relation σ.symm l) i w fun k => e (by
  have := congrFun (phi_mul_vec_compat σ.toRingHom (ex s.H (-(σ.symm ∘ Z))) a) i
  rw [(h_mu_property s).ex_base_change, show σ.toRingHom ∘ (-(σ.symm ∘ Z)) = -Z from funext fun j => by simp] at this
  exact this.trans ((congrArg σ k).trans (map_zero σ)))
theorem image_of_subset_stays_in_domain {S : zeta_measure_structure} (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (m : (S.C D).is_Galois_equivariant_pair σ y y u) (T : D.stewart_theorem_identity U y) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) :
    matrix_quadratic_form_bounds.F.g_S_bound ((S.C D).transfer_relation_at_N σ u M) (jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)) ⊆ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) := by
  obtain ⟨U', -, action_preserves_C, rk, -, h⟩ := (matrix_conjugate S D σ y y u m).2.2 U T
  obtain ⟨⟨u', w, -⟩, -, -, k⟩ := transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class _) σ y y u m
  obtain rfl : U = U' := Submodule.eq_of_le_of_finrank_le (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left
    (transfer_structure_congruence.k D u u' w _ _ (inf_idem U ▸ ((transfer_structure_congruence.k D u u' w _ _ (unit_l_adic_element D _ σ y u U m T)).2.1 _ _ action_preserves_C).1 :)).1)) rk.le
  rintro z ⟨_, ⟨β, b, x, n, rfl⟩, r⟩
  obtain ⟨x', n', v, mv, h⟩ := h x n
  obtain ⟨γ, l, e, c⟩ := h M M0
  obtain ⟨x₁, n₁, rfl⟩ := e.ge n'
  have := ((transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class _) σ _ _ v mv).2.2.1 _ (inv_mem l)).1
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] at this
  obtain ⟨δ, d, _, rfl, rfl⟩ := ((k M x x₁ M0 block_matrix_type ⟨_, this, by
    simpa only [Units.inv_mul_cancel_left] using relation_M_multiplicative γ⁻¹.1 c⟩).2 _ z r).1 ⟨β, b, x, rfl, rfl⟩
  exact ⟨δ, d, _, n₁, rfl⟩
theorem bounded_set_covered_by_image (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (T : D.stewart_theorem_identity U y) {B : Set (vec_2 D.n ℝ)} (m : y ∈ B)
    (h : ∀ M, 0 < M → ∃ γ ∈ D.tag_of M, B ⊆ multiplicative_action_instance γ '' D.shifted_set U y) : B ⊆ D.shifted_set U y := by
  have f := (derive_transcendence_axioms_from_chain D U y T.1).1 {y} (Set.singleton_subset_iff.2 T.1.1) isCompact_singleton
  obtain ⟨Y, r⟩ : ∃ Y, ∀ M, 0 < M → ∃ γ ∈ D.tag_of M, B ⊆ Y ∧ multiplicative_action_instance γ '' D.shifted_set U y = Y := by
    by_contra! c
    choose M p k using c
    obtain ⟨γ, l, b⟩ := h _ (Finset.prod_pos fun a (_ : a ∈ f.toFinset) => p a)
    exact k _ γ (set_antitone_in_M (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 ⟨⟨γ, (mem_set_iff_norm_and_coprime.1 l).1, rfl⟩, y, b m, rfl⟩)) l) b rfl
  have k := fun {M γ} (l : γ ∈ D.tag_of M) => action_preserves_subspace_and_rank D D _ U y (scaled_hom_implies_lattice_hom (unit_for l)) T.1
  simp only [show ∀ γ : gl_int D.n, (map_to_real_x (int_vec_to_rat γ)).mulVec = multiplicative_action_instance γ from fun γ => funext (hom_group_action_equiv γ)] at k
  obtain ⟨δ, d, b, rfl⟩ := r 1 one_pos
  have c : perm_agreeing_below (fun _ => 1) U (U.map (int_vec_to_rat δ).mulVecLin) := fun M p v n => by
    obtain ⟨γ, l, -, e⟩ := r M p
    exact ⟨γ.1 *ᵥ v, ((field_descent_valuation_3 D _ _).2 ((k l).2.2.2.2 T)).2.2 _ _ (k d).1 ((k l).2.1.symm.trans (e.trans (k d).2.1)).le
      ⟨_, n, (transfer_structure_congruence.embedding_mul_vec _ _).symm⟩, transfer_structure_congruence.approx_cong_vec_mul (transfer_structure_congruence.relation_M_symmetric (mem_set_iff_norm_and_coprime.1 l).2) v⟩
  rw [(k d).2.1, ← Submodule.eq_of_le_of_finrank_le (fun v n => transfer_structure_congruence.dual_submodule_rational_iff.1 (by
    simpa [transfer_structure_congruence.one_in_subgroup] using (transfer_structure_congruence.equiv_iff_span_map (.const 1)).1 c _ (transfer_structure_congruence.dual_submodule_rational_iff.2 n))) (Submodule.finrank_map_le _ U)] at b
  exact fun v n => ⟨(b n).1, sub_sub_sub_cancel_right v y _ ▸ sub_mem (b n).2 (b m).2⟩

theorem galois_stability_of_solution_set_power_series_solution_and_eigenvalue (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (cartan_element_bracket_action : ring_homomorphism_properties) (component_x : master_axioms) (main_bounded_result : approximate_eigenvector_condition) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (ta : bounded_theta_existence_p_adic_valuation_galois_2)
    (ln : exponential_map_uniqueness_condition) (commutator_x : orbit_covered_by_translates) (triple_y_one_one_y_inv : orbit_local_density_condition) (log2_color_count : uniform_existence_over_group) (gt : membership_characterization_field_extension_approximation) (kt : lie_algebra_propagation) (tuple_x : galois_equivariance_condition) (S : zeta_measure_structure) : galois_stability_of_solution_set_field_extension_approximation S := by
  intro D G ite_choice g hg ξ y E U t σ on ge hσ z hz
  have shifted_finsupp_construction := G.eq_on_X_from_aeq.2.2.2
  have p := implies_frame_at_zero (s := G.toapprox_condition_A) on
  obtain ⟨q, q_bracket_bound, pm_identity, Λ, A⟩ := log2_color_count D _ E y p U t ge
  have q_bracket_bound := q_in_of_G_membership q_bracket_bound
  refine (image_membership_annihilator_equiv gt A q_bracket_bound.1).2 ⟨?_, ?_⟩
  · obtain ⟨θ, N, -, T⟩ := (ta D).choose_spec y p.1 t (∑ i, (t i).natAbs) (fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (by simp) (Finset.mem_univ i)) (computable_snd_snd_triple ge)
    obtain ⟨f, c, -, -, e, k⟩ := coefficient_true_branch T p (computable_snd_snd_triple ge)
    have hK := fixed_field_membership shifted_finsupp_construction.fin.2.1 on hσ
    obtain ⟨u, m⟩ := fixed_element_existence on hσ (hK _ shifted_finsupp_construction.fin.2.2)
    obtain ⟨u', w, -⟩ := (transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class _) σ y y u m).1
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ (ad D.L ℚ (cast_vec_int_to_rat t)) ▸ T.2.1
    have off_diag_param : σ.toRingHom.comp ξ = ξ := RingHom.ext hσ
    have := lift_factorization_existence p (e.symm.trans (shifted_finsupp_construction.p_adic_main_theorem g hg g hg σ N _ _ ξ ξ y y E E E E u u c hK T.1 m (f.symm ▸ m) ((transfer_structure_congruence.span_of_algebra_map_image D u u' w).2.2.2 _ _ Q
      ((transfer_structure_congruence.span_of_algebra_map_image D u u' w).1 _ _ ⟨1, t, t, one_pos, by simp, by simp, fun N p i => cartan_element_bracket_action D _ σ y u m t (computable_snd_snd_triple ge) N i p⟩).2.2.2.2.1)
      on (f.symm ▸ on) (off_diag_param.symm ▸ on) (f.symm ▸ off_diag_param.symm ▸ on) e))
    have h := (k z).1 ((image_membership_annihilator_equiv gt A q_bracket_bound.1).1 hz).1
    rw [sub_mulVec, sub_eq_zero, one_mulVec] at h
    rw [k, sub_mulVec, sub_eq_zero, one_mulVec, this]
    exact (phi_mul_vec_compat σ.toRingHom c z).trans (congrArg _ h)
  have hτ : ∀ r, σ.symm (ξ r) = ξ r := fun r => σ.symm_apply_eq.2 (hσ r).symm
  have ζ := fixed_field_membership shifted_finsupp_construction.fin.2.1 on hτ _ shifted_finsupp_construction.fin.2.2
  obtain ⟨u, m⟩ := fixed_element_existence on hτ ζ
  obtain ⟨V, -, T, e⟩ := (field_descent_valuation_3 D U y).1 (strong_implies_weak_condition ge.1)
  obtain ⟨f1, -, f2⟩ := triple_y_one_one_y_inv D _ U t y Λ _ A
  have r1 := map_weight_support_and_adic_conditions_3 q_bracket_bound σ.symm.toRingHom
  have r2 := quotient_ker_map_first pm_identity σ.symm.toRingHom
  have minimum_exponential_sum_implies_zero_derivative := phi_mul_vec_compat σ.symm.toRingHom q
  generalize q.map σ.symm.toRingHom = r at r1 r2 minimum_exponential_sum_implies_zero_derivative
  have p' := Lie_mul_stability p r1.1 r2
  have i : ∀ v : vec_2 G.s.N ℂ, σ.symm.toRingHom ∘ σ ∘ v = v := fun v => funext fun j => σ.symm_apply_apply _
  have p_lifts_to_ring : filtration_structure_filtration_weight_decomposition G.toapprox_condition_A Λ (r * E) ⊆ D.shifted_set U y := e ▸ bounded_set_covered_by_image field_descent_valuation_3 action_preserves_subspace_and_rank derive_transcendence_axioms_from_chain T ⟨0, fun _ b => (b rfl).elim, p'⟩ fun M M0 => by
    have M0 : 0 < 3 * M := by omega
    have block_matrix_type := dvd_mul_right 3 M
    have b := ((S.C D).base _ M0 block_matrix_type).1
    refine (commutator_x D _ _ y p' Λ (3 * M) V y T.1 fun Z w' l L' => ?_).imp fun γ => .imp_left fun h => set_antitone_in_M (dvd_mul_left M 3) h
    obtain ⟨w, L⟩ := ((ln D _ _ y A.2.1).2.2.2.2 _ (ad_L_Z_cubed_zero (composition_with_automorphism_preserves_relation σ l))).1
    have v : q *ᵥ q⁻¹ *ᵥ (σ ∘ Z) = σ ∘ Z := by rw [mulVec_mulVec, mul_nonsing_inv _ (bounded_det_F q_bracket_bound), one_mulVec]
    exact (tuple_x D _ _ _ _ g ξ y E _ u _ _ _ w w' ite_choice M0 block_matrix_type on hτ ζ m ((main_bounded_result D _ _ _ _ M0 block_matrix_type b _).1 (component_x D _ _ _ _ M0 block_matrix_type b V y T.1).1.1)
      (scaling_invariance_of_relation q_bracket_bound.1 pm_identity (v.symm ▸ L)) (scaling_invariance_of_relation r1.1 r2 (((minimum_exponential_sum_implies_zero_derivative _).trans ((congrArg _ v).trans (i Z))).symm ▸ L')) (L.2.mono fun z h =>
        ⟨1, one_mem _, _, e.ge (f1 ⟨_, scalar_multiple_q_submodule_and_formal_series (composition_with_automorphism_preserves_relation σ l) z, h⟩), (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one _).symm⟩)).mono fun z h => image_of_subset_stays_in_domain matrix_conjugate unit_l_adic_element m T M0 block_matrix_type h
  have := automorphism_composition_preserves_property σ (kt G.toapprox_condition_A Λ (q * r⁻¹) {Z | main_arithmetic_geometry_results G.H G.μ Λ Z ∧ ∃ Z', main_arithmetic_geometry_results G.H G.μ Λ Z' ∧ strict_weight_vanishing G.H G.μ (ex G.H (-Z') * (q * r⁻¹) * ex G.H Z)}
    (bounded_mul_F q_bracket_bound (action_inverse_id r1)).1 (fun _ h => h) (fun P h Z l => ?_) (r *ᵥ z) (by
      rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (bounded_det_F r1)]; exact (image_membership_equiv A q_bracket_bound.1).1 hz))
  · rw [← i z, minimum_exponential_sum_implies_zero_derivative] at this
    exact (funext fun j => σ.apply_symm_apply _ : σ ∘ σ.symm.toRingHom ∘ (q *ᵥ σ ∘ z) = _) ▸ this
  obtain ⟨⟨w, L⟩, o⟩ := (ln D _ _ y p').2.2.2.2 _ (ad_L_Z_cubed_zero l)
  have := congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z) P).eq_of_eventuallyEq analyticOnNhd_const
    ((L.2.and ((tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((o w L).2.trans_tendsto tendsto_id), L.2.mono fun z h =>
      p_lifts_to_ring ⟨_, scalar_multiple_q_submodule_and_formal_series l z, h⟩⟩).eventually f2)).mono fun z ⟨b, Z', l', b'⟩ => h (z • Z) ⟨scalar_multiple_q_submodule_and_formal_series l z, Z', l', ?_⟩)) 1
  · simpa using this
  obtain ⟨f, -, k, v⟩ := uniqueness_up_to_Lie (neg_Z_equiv.2 b) (neg_Z_equiv.2 b')
  rwa [← mul_assoc, lift_factorization_existence p (q := ex G.H (-Z') * q) (c := f * ex G.H (-(z • Z)) * r) (by simp only [Matrix.mul_assoc]; exact v),
    mul_nonsing_inv_cancel_right _ _ (bounded_det_F r1), mul_assoc, (h_mu_property _).ex_negation_inverse (scalar_multiple_q_submodule_and_formal_series l z), mul_one]

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.linear_embedding_extension

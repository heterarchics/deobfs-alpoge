import Proofs.zero_locus_orbit_invariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_finite_fiber_structure
open Matrix Module almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.F (theta_specialization g_S_bound)
open almost_complex_lattice_automorphic.L (field_property_instance)
open almost_complex_lattice_automorphic.bounded_lattice_approximation (subset_of_saturation y_in equivalence_of_members)

theorem matrix_vec_mul_divisibility {n : ℕ} {N : ℤ} (A : sq_matrix n ℤ) {w : vec_2 n ℤ} (h : ∀ j, N ∣ w j) (i : Fin n) : N ∣ (A *ᵥ w) i := by
  unfold mulVec dotProduct
  exact Finset.dvd_sum fun j _ => (h j).mul_left _

theorem joint_condition_transfer (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) {D : data_bundle_almost_complex_lattice_automorphic} {U V : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} (ht : D.stewart_theorem_identity U y)
    (hn : D.compatible_tau_lie V x) (s : D.shifted_set U y ⊆ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set V x)) (r : finrank ℚ V ≤ finrank ℚ U) :
    ∃ γ ∈ D.tag_of 3, V.map (int_vec_to_rat γ).mulVecLin = U ∧ multiplicative_action_instance γ '' D.shifted_set V x = D.shifted_set U y := by
  obtain ⟨γ, a, h⟩ := (derive_transcendence_axioms_from_chain D V x hn).2 3 U y ht.1 s
  obtain ⟨b, e, -⟩ := bounded_lattice_approximation.transpose_2 field_property_instance action_preserves_subspace_and_rank (gamma_in_level3_implies_L_property a) hn
  rw [e] at h
  obtain rfl := Submodule.eq_of_le_of_finrank_le (((field_descent_valuation_3 D U y).2 ht).2.2 _ _ b h) ((rho_map_commutes_ring_hom γ V).le.trans r)
  exact ⟨γ, a, rfl, e.trans (equivalence_of_members (h (y_in ht.1.1)).2).symm⟩

theorem matrix_entry_bound_conjTranspose (base : divisibility_base_property) (alg : master_axioms) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (c2 : F.main_rank_bound) (k : K)
    (m0 : galois_analytic_division_framework) (tr : filter_measure_preservation_under_transfer) (main_result_step_three : m_def_11) (main_result_final : functor_preserves_tg) : pair_zmod_function_space := by
  intro D T σ y y' u U co m ht
  have rk : ∀ {σ a b u} {V V' : nat_le_mul_class D.n}, T.is_Galois_equivariant_pair σ a b u → perm_agreeing_below u V V' → finrank ℚ V ≤ finrank ℚ V' := fun m c =>
    let ⟨_, w, _⟩ := (m0 D T _ _ _ _ m).1; (k D _ _ w _ _ c).1
  obtain ⟨U', ht', r, d, exists_subalgebra_with_measure_equality⟩ : ∃ U', D.stewart_theorem_identity U' y' ∧ finrank ℚ U' = finrank ℚ U ∧ D.product_height U' y' = D.product_height U y ∧
      T.transfer_set_map σ u (D.shifted_set U y) (D.shifted_set U' y') := by
    obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
    obtain ⟨u', m', fl⟩ := conjugate_sandwich_eq_id m0 m
    obtain ⟨U₁, x₁, _, _, t₁, -, m₁, k₁, s₁⟩ := main_result_final D T σ.symm y' y u' U y co m' ht
    obtain ⟨U₂, x₂, _, _, t₂, -, m₂, k₂, s₂⟩ := main_result_final D T σ y y' u U₁ x₁ co m t₁
    have z := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U y ht.1
    have z₁ := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U₁ x₁ t₁.1
    have ch := (tr D 3 _ θ 𝒯 three_pos dvd_rfl b T _ _ _ _ co m' _ z₁.1.1).2.2.2
    rw [← fl 3 three_pos] at s₁ ch
    have s₀ : jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y) ⊆ g_S_bound (flip (T.transfer_relation_at_N σ u 3)) (jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U₁ x₁)) := fun p a =>
      (T.tot 3 σ y y' u three_pos dvd_rfl m p (subset_X z.1.1 a)).imp fun _ r => ⟨s₁ ⟨p, a, r⟩, r⟩
    have r₁ := rk m₁ k₁
    have r₂ := rk m₂ k₂
    obtain ⟨γ, a, e₀, e⟩ := joint_condition_transfer field_descent_valuation_3 action_preserves_subspace_and_rank derive_transcendence_axioms_from_chain ht t₂.1 (((subset_of_saturation _ _).trans s₀).trans s₂) (r₂.trans r₁)
    rw [← orbit_closure_translation_invariant (S := D.shifted_set U₂ x₂) a, e] at s₂
    rw [← s₀.antisymm s₂] at ch
    obtain ⟨δ, a', h, exists_subalgebra_with_measure_equality⟩ := main_result_step_three D T σ y y' u U₁ x₁ _ co m t₁.1 (y_in ht.1.1) (fun _ => And.left)
      (le_H_plus_one_times_pi D U y ht.1).2.2.2.2.2.2.2.1 fun p a => s₀ (subset_of_saturation _ _ a)
    obtain ⟨c, e', d, -, t⟩ := action_preserves_subspace_and_rank D D _ U₁ x₁ ((field_property_instance D 3).2 δ (gamma_in_level3_implies_L_property a')) t₁.1
    rw [← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, e'] at h exists_subalgebra_with_measure_equality
    exact ⟨_, ((field_descent_valuation_3 D _ _).2 (t t₁)).1 y' h, (rho_map_commutes_ring_hom δ U₁).trans (r₁.antisymm (e₀ ▸ (rho_map_commutes_ring_hom γ U₂).trans_le r₂)),
      ((galois_gl_finite_fiber_3 D _ _ c).1 y' h).2.trans (d.trans (z₁.2.symm.trans ((congrArg sSup ch.symm).trans z.2))), equivalence_of_members h.2 ▸ exists_subalgebra_with_measure_equality⟩
  refine ⟨U', ht', ?_, r, d, fun x a => ?_⟩
  · obtain ⟨V, x'', x, v, t, hg, m₂, k₂, s⟩ := main_result_final D T σ y y' u U' y' co m ht'
    obtain ⟨γ, a, rfl, e⟩ := joint_condition_transfer field_descent_valuation_3 action_preserves_subspace_and_rank derive_transcendence_axioms_from_chain ht t.1 (fun p a => let ⟨q, b, r⟩ := exists_subalgebra_with_measure_equality 3 three_pos p a
      s ⟨q, subset_of_saturation _ _ b, r⟩) ((rk m₂ k₂).trans r.le)
    rintro N p A ⟨s, s1, s2⟩
    obtain ⟨_, b, w, m₁, c⟩ := exists_subalgebra_with_measure_equality N p _ (e.subset ⟨x'', y_in t.1.1, rfl⟩)
    obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x'' x v m₂).2.1 γ a _ w m₁
    obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := k₂ N p (γ⁻¹.1 *ᵥ A) (by
      rwa [bounded_lattice_approximation.embedding_mul_vec, ← s2, mulVecLin_apply, mulVec_mulVec, int_vec_to_rat, (L.gl_int_to_matrix_R_inv γ).2, one_mulVec])
    refine ⟨β.1 *ᵥ B, (c2 D U' y' β a' ht' (hg.2 β a' b)).1.le ⟨_, bound_iterated, (bounded_lattice_approximation.embedding_mul_vec _ B).symm⟩, fun i => ?_⟩
    have := dvd_add (approx_cong_vec_mul (relation_M_transitive (approx_cong_mul (relation_M_symmetric c) congruent_mod_N_refl) (c' N p)) (γ⁻¹.1 *ᵥ A) i)
      (matrix_vec_mul_divisibility β.1 k_leq_R_bound i)
    rwa [mulVec_mulVec, Units.mul_inv_cancel_right, ← Pi.add_apply, mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel] at this
  obtain ⟨q, -, v, m₀, -⟩ := exists_subalgebra_with_measure_equality 1 one_pos x a
  obtain ⟨Y, -, h⟩ := matrix_quadratic_form_bounds.poly_q.integer_weight_existence ((derive_transcendence_axioms_from_chain D U' y' ht'.1).1 {q} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m₀).2.1)
    isCompact_singleton) (fun Y n => ∃ β ∈ D.tag_of 3, multiplicative_action_instance β⁻¹ '' D.shifted_set U' y' = Y ∧ multiplicative_action_instance β q ∈ D.shifted_set U' y' ∧ congruent_mod_n n (β.1 * v n) (u n))
    (fun Y n n' p d ⟨β, a, e, b, c⟩ => ⟨β, a, e, b, relation_M_transitive (approx_cong_mul congruent_mod_N_refl ((T.wf _ _ _ _ m₀).2.2.2.1 n n' p d))
      (relation_M_transitive (approx_cong_of_dvd d c) (relation_M_symmetric ((T.wf _ _ _ _ m).2.2.2.1 n n' p d)))⟩) fun n p => by
      obtain ⟨z, b, w, m₁, c⟩ := exists_subalgebra_with_measure_equality n p x a
      obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x q v m₀).2.1 1 (one_mem _) z w (by rwa [bounded_lattice_approximation.gl_rep_one])
      exact ⟨_, ⟨⟨β⁻¹, gamma_in_level3_implies_L_property (inv_mem a'), rfl⟩, q, ⟨_, b, action_inv_left β q⟩, rfl⟩, β, a', rfl, b,
        relation_M_transitive (relation_M_symmetric (c' n p)) (by rwa [Units.val_one, mul_one])⟩
  obtain ⟨β, a', e, b, -⟩ := h 1 one_pos
  refine ⟨_, b, _, ((m0 D T σ x q v m₀).2.2.1 β a').1, fun N p => ?_⟩
  obtain ⟨β', a'', e', -, c⟩ := h N p
  have := approx_cong_mul (congruent_mod_N_refl (A := (β * β'⁻¹).1)) c
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right] at this
  exact ⟨_, mul_mem a' (inv_mem a''), by rw [L.action_composition_group_action_height_bounds_2, e', inverse_image_symmetry e], this⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_finite_fiber_structure

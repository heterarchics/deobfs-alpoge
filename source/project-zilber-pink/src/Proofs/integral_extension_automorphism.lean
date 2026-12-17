import Proofs.p_adic_gamma_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism span_of_bilinear_pair
open arithmetic_galois_representation_data.structure_equiv_lift (local_inclusion_map_is_injective_graded_algebra_evaluation_complex ev_eq_implies_f_eq_f ext_iota_commutes)
theorem a_le_t_minus_invR_times_J_t_eq_one (a1 : tree_edge) (monomial_to_poly : period_axiom) (p_adic_norm_formula : H.m_def_14) (coefficient_true_branch : galois_analytic_division_framework.morphism_transfer_property) : differential_order := fun D C T o m is => by
  classical
  obtain ⟨ζ, w_theta_transform, property_under_scaling⟩ := is.property_under_scaling
  obtain ⟨ζ', zeta_prime_is_algebraic, fiber_norm_scaling⟩ : ∃ ζ' : ℂ, IsAlgebraic ℚ ζ' ∧ ((∀ i, D.symplectic_change_of_basis 3 T.k fun y => C.θ 3 y i) → ∀ σ x x' x'' u u'' α β, σ ζ' = ζ' →
      D.matroid_isomorphism D α → D.matroid_isomorphism D β → C.is_Galois_equivariant_pair σ x x' u → C.is_Galois_equivariant_pair σ (transpose_2 α x) x'' u'' → canonical_submodule_pair u u'' α β → ∀ i j,
        σ (C.θ 3 (transpose_2 α x) i / (D.twisted_determinant (le_pow_base_bound α) x ^ T.k * C.θ 3 x j)) = C.θ 3 (transpose_2 β x') i / (D.twisted_determinant (le_pow_base_bound β) x' ^ T.k * C.θ 3 x' j)) := by
    by_cases h : ∀ i, D.symplectic_change_of_basis 3 T.k fun y => C.θ 3 y i
    · exact (p_adic_norm_formula D C T.k h).imp fun _ p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨0, isAlgebraic_zero, fun p => (h p).elim⟩
  refine ⟨.adjoin ℚ {ζ, ζ', C.ζ 3}, IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl | rfl)
    exacts [w_theta_transform.isIntegral, zeta_prime_is_algebraic.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral]), fun s K ε W ψ l H N drop_prefix_x le => ?_⟩
  obtain ⟨-, den, pull, val, -, compatible_structure_canonical_family, reg, -⟩ := a1 D C s K T o m ε W ψ l H N drop_prefix_x
  have pl : ∀ {M γ}, γ ∈ D.tag_of M → ∀ {y}, y ∈ D.X → ∀ a z, W.set_indicator_representation y (W.π (map_int_to_rat γ.1) a) z ↔ W.set_indicator_representation (multiplicative_action_instance γ y) a z := fun g _ t a z =>
    hom_group_action_equiv _ _ ▸ pull 1 _ (unit_for g) _ t a z
  refine ⟨fun σ y y' u fx m₀ => ?_, fun M l a h => ?_⟩
  swap
  · obtain ⟨A, hA⟩ := galois_descent drop_prefix_x coefficient_true_branch l h
    refine ⟨insert ⟨ζ, mem_algebraicClosure_iff.2 w_theta_transform⟩ (insert ⟨C.ζ M, mem_algebraicClosure_iff.2 (C.base M l.1 l.2).2⟩ A), fun σ f => ?_⟩
    have total_scale : σ (C.ζ M) = C.ζ M := f _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨y', u, m₀, c⟩ := (C.ex M σ l.1 l.2 total_scale).1 _ (mem_connectedComponentIn D.mem)
    obtain ⟨Φ, submatrix_2, -, mv⟩ := property_under_scaling σ _ _ u (f _ (Finset.mem_insert_self _ _)) m₀ (C.wf _ _ _ _ m₀).2.2.1
    obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) submatrix_2.2.1
    have := matrix_conjugate drop_prefix_x m₀ submatrix_2.2.1 mv hΨ l h
    rw [hA (fun c p => f c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p))) total_scale m₀ c submatrix_2.2.1 mv hΨ] at this
    exact ⟨⟨_, _, _, m₀, c⟩, fun x x' v z mk c' => this x x' v z mk (relation_M_transitive c' (relation_M_symmetric c))⟩
  have frobenius_lift_degree_bound_result : ∀ c ∈ ({ζ, ζ', C.ζ 3} : Set ℂ), σ c = c := fun c p => fx c (le (IntermediateField.subset_adjoin _ _ p))
  obtain ⟨Φ, submatrix_2, vector_x, mv⟩ := property_under_scaling σ _ _ u (frobenius_lift_degree_bound_result _ (.inl rfl)) m₀ (C.wf _ _ _ _ m₀).2.2.1
  obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) submatrix_2.2.1
  have gamma_symplectic_properties : ∀ {M a}, chain_threshold_structure M → a ∈ W.OpSubgroupStructure M → W.compatible_data σ M (u M) a (Ψ a) := matrix_conjugate drop_prefix_x m₀ submatrix_2.2.1 mv hΨ
  have adic_complete_add_hom_zero : ∀ (a b : W.F) (S : Finset W.F) (L : ℕ), 0 < L → (∀ x x' v, (∀ c ∈ S, ∃ z, W.set_indicator_representation x c z) → C.is_Galois_equivariant_pair σ x x' v →
      congruent_mod_n L (v L) (u L) → ∃ z, W.set_indicator_representation x' (Ψ a) z ∧ W.set_indicator_representation x' b z) → Ψ a = b := fun a b S L p h => by
    obtain ⟨M, l, q⟩ := compatible_structure_canonical_family (a - Ψ.symm b)
    obtain ⟨x, t, e⟩ := den (insert (a - Ψ.symm b) S)
    obtain ⟨z, e1, e2⟩ := e _ (Finset.mem_insert_self _ _)
    have p' := mul_pos p l.1
    obtain ⟨x', v, mk, c⟩ := C_relation_eval_divisibility m₀ p' (l.2.mul_left L) t
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := h x x' v (fun c p => (e c (Finset.mem_insert_of_mem p)).imp fun _ p => p.1) mk
      (teichmuller_downward mk m₀ p' (dvd_mul_right _ _) c)
    have := gamma_symplectic_properties l q x x' v z mk (teichmuller_downward mk m₀ p' (dvd_mul_left _ _) c) e1
    rw [map_sub, Ψ.apply_symm_apply] at this
    rw [sub_eq_zero.1 (e2 ((map_eq_zero σ).1 ((uniqueness_matrix_modular_reduction_p_adic this (aeval_sub_2 w_of_EE_identity w_of_WEx_identity)).trans (sub_self w)))), Ψ.apply_symm_apply]
  have main_bounded_result : ∀ l, T.φ (ψ (W.ζ 1 l)) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := drop_prefix_x.main_bounded_result 1 l
    rw [map_one, inv_one, map_one] at this
    exact eq_div_of_mul_eq ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 T.nu_nonzero_parabolic.1) this
  refine ⟨Ψ, fun c c' e => ψ.injective (T.φ.injective ?_), fun i l => ψ.injective (T.φ.injective ?_), fun M l a =>
    ⟨⟨fun h => invariant_characterization.2 fun γ g => ?_, fun h => invariant_characterization.2 fun γ g => (adic_complete_add_hom_zero a _ {a} M l.1 fun x x' v e mk c => ?_).symm⟩, gamma_symplectic_properties l⟩,
    fun d α β x₁ x₁' u₁ h h' m₁ l₁ i l => ?_⟩
  · rw [hΨ, drop_prefix_x.cs, drop_prefix_x.cs, ext_iota_commutes]
    exact congrArg _ (ev_eq_implies_f_eq_f fun x => (submatrix_2.1 c x).trans (e.symm.trans (AlgHom.commutes (T.ev x) c').symm))
  · rw [hΨ, arithmetic_data_bundle_integral_extension_automorphism.f, map_div₀, map_div₀, main_bounded_result, main_bounded_result, div_div_div_cancel_right₀ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 T.nu_nonzero_parabolic.1), map_div₀, ext_iota_commutes, ext_iota_commutes, vector_x, vector_x]
  · obtain ⟨M₁, l₁, q⟩ := compatible_structure_canonical_family a
    obtain ⟨x, t, e⟩ := den {a, W.π (map_int_to_rat γ.1) a, W.π (map_int_to_rat γ.1) a - a}
    obtain ⟨z₁, e1, -⟩ := e a (by simp)
    obtain ⟨z₂, e2, -⟩ := e (W.π (map_int_to_rat γ.1) a) (by simp)
    obtain ⟨z, g_inverse_lipschitz, eventually_property_c_at_top⟩ := e (W.π (map_int_to_rat γ.1) a - a) (by simp)
    have p := mul_pos l.1 l₁.1
    obtain ⟨x', v, mk, c⟩ := C_relation_eval_divisibility m₀ p (l.2.mul_right M₁) t
    obtain ⟨x'', v', mk', c'⟩ := C_relation_eval_divisibility m₀ p (l.2.mul_right M₁) (group_action_preserves_subset g t)
    obtain ⟨δ, d3, rfl, h_card_bound_27⟩ := two_relations_factor mk (C_relation_right_action_scaling mk' (set_antitone_in_M l.2 g) t)
    have matrix_fderiv : δ ∈ D.tag_of M := mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 d3).1, congruent_mod_N_iff_map_zmod.2 (cancel_unit_mod_N mk l.1 (by
      rw [← map_mul, ← congruent_mod_N_iff_map_zmod.1 (h_card_bound_27 M l.1), map_mul, congruent_mod_N_iff_map_zmod.1 (mem_set_iff_norm_and_coprime.1 g).2, map_one, mul_one, one_mul,
        congruent_mod_N_iff_map_zmod.1 (teichmuller_downward mk' mk p (dvd_mul_right _ _) (relation_M_transitive c' (relation_M_symmetric c)))]))⟩
    have k := (pl matrix_fderiv (C.wf _ _ _ _ mk).2.1 _ _).2 (gamma_symplectic_properties l₁ q _ _ v' z₂ mk' (teichmuller_downward mk' m₀ p (dvd_mul_left _ _) c') ((pl g t _ _).1 e2))
    rw [invariant_characterization.1 h δ matrix_fderiv] at k
    exact sub_eq_zero.1 (eventually_property_c_at_top ((uniqueness_matrix_modular_reduction_p_adic g_inverse_lipschitz (aeval_sub_2 e2 e1)).trans (sub_eq_zero.2 (σ.injective
      (uniqueness_matrix_modular_reduction_p_adic k (gamma_symplectic_properties l₁ q _ _ v z₁ mk (teichmuller_downward mk m₀ p (dvd_mul_left _ _) c) e1))))))
  · obtain ⟨z, e⟩ := e a (Finset.mem_singleton_self a)
    exact ⟨σ z, gamma_symplectic_properties l h _ _ v z mk c e, (pl g (C.wf _ _ _ _ mk).2.1 _ _).2 (gamma_symplectic_properties l h _ _ _ z (C_relation_left_action_scaling mk (set_antitone_in_M l.2 g))
      (one_mul (u M) ▸ relation_M_multiplicative (mem_set_iff_norm_and_coprime.1 g).2 c) e)⟩
  · obtain z0 | z0 := eq_or_ne (W.ζ 1 i) 0
    · rw [z0, div_zero, div_zero, map_zero]
    obtain ⟨M, iterated_schwartz_lemma_alg_closed, q⟩ := compatible_structure_canonical_family (W.ζ α l / W.ζ 1 i)
    have p := mul_pos three_pos (pow_pos h.1 2)
    refine adic_complete_add_hom_zero _ _ (Finset.univ.image (W.f i)) (M * (3 * d ^ 2)) (mul_pos iterated_schwartz_lemma_alg_closed.1 p) fun x x' v e mk c => ?_
    obtain ⟨t, t', abs_le_one_cases, -⟩ := C.wf _ _ _ _ mk
    have theta_nonvanishing_teichmuller_lift_congruence : C.θ 3 x i ≠ 0 := fun z => by
      obtain ⟨I, n, -⟩ := m.derivative_injectivity (o.sec x)
      obtain ⟨a, ha⟩ := drop_prefix_x.is.2.1.2
      rw [map_mul, ha x t] at n
      have n' := right_ne_zero_of_mul (left_ne_zero_of_mul n)
      obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := (((val 1 1 positive_d _ i).2 x t).2 n').2
      obtain ⟨w, -, w_of_EE_identity, -⟩ := e (W.f i (ε (I 0))) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have := map_mul (W.ev x) ⟨_, w_of_EE_identity⟩ ⟨_, bound_iterated⟩
      rw [k_leq_R_bound, z, zero_div, mul_zero, show (⟨_, w_of_EE_identity⟩ * ⟨_, bound_iterated⟩ : W.L x) = 1 from Subtype.ext (show W.f _ _ * W.f _ _ = 1 by
        rw [arithmetic_data_bundle_integral_extension_automorphism.f, arithmetic_data_bundle_integral_extension_automorphism.f, div_mul_div_cancel₀ z0, div_self ((reg x t _).1 n').1]), map_one] at this
      exact one_ne_zero this
    obtain ⟨-, -, ρ, product_triple_homomorphism, hρ⟩ := (C.ex 3 σ three_pos dvd_rfl (frobenius_lift_degree_bound_result _ (.inr (.inr rfl)))).2 _ _ _ mk abs_le_one_cases
    have h_lift_indep : C.θ 3 x' i ≠ 0 := by
      rw [hρ]
      exact mul_ne_zero product_triple_homomorphism ((map_ne_zero σ).2 theta_nonvanishing_teichmuller_lift_congruence)
    obtain ⟨A, a⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
    obtain ⟨B, b⟩ := (iff_integral_extension_automorphism.1 h').2.2.2.2.1
    obtain ⟨w, complement_wrt_subalgebra_sup, lw, -⟩ := (monomial_to_poly D C σ d α x x' v h mk).2.2 β A B (u₁ (3 * d ^ 2)) 3 h' a b ⟨three_pos, dvd_rfl⟩
      (relation_M_transitive (relation_M_symmetric (lift_matches_truncation m₁ p (dvd_mul_right _ _))) (C.wf _ _ _ _ m₁).2.2.1) (congruent_mod_N_iff_map_zmod.2 (by
        rw [map_mul, map_mul, rank_multiplicative_identity m₀ m₁ l₁ a b _ p, congruent_mod_N_iff_map_zmod.1 (teichmuller_downward mk m₀ (mul_pos iterated_schwartz_lemma_alg_closed.1 p) (dvd_mul_left _ _) c)]))
    refine ⟨_, gamma_symplectic_properties iterated_schwartz_lemma_alg_closed q _ _ v _ mk (teichmuller_downward mk m₀ (mul_pos iterated_schwartz_lemma_alg_closed.1 p) (dvd_mul_right _ _) c) (((val d α h i l).2 x t).2 theta_nonvanishing_teichmuller_lift_congruence).1, ?_⟩
    rw [drop_prefix_x.is.2.2, fiber_norm_scaling (fun i => mul_one T.k ▸ (drop_prefix_x.is.2.1.1.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X _ _, fun _ _ =>
      (MvPolynomial.eval_X _).symm⟩) σ x x' _ v w α β (frobenius_lift_degree_bound_result _ (.inr (.inl rfl))) (lift_map_ring_equiv_compat h) (lift_map_ring_equiv_compat h') mk complement_wrt_subalgebra_sup lw, ← drop_prefix_x.is.2.2]
    exact (((val d β h' i l).2 x' t').2 h_lift_indep).1
end almost_complex_lattice_automorphic.integral_extension_automorphism

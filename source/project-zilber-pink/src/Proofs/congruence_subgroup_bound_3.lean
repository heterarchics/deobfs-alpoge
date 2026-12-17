import Proofs.opaque_zero_set_result
import Proofs.lifting_condition_fixed_pt

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial good_triples_height.siegel_parabolic_covering
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem congruence_subgroup_spec_bound (H : derivation_basis_structure) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) (transfer_integral_closure : orbit_stabilizer_axioms) (f_i_nonzero : height_machine_full_bundle) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (tr : transfer_principle_theta_series_lie_algebra) (bound_iterated : germ_valuation_axioms) (hb : measurable_bounded_measurable_bounded_integrability) (weighted_matrix_sum : transcendence_rank_stratification_properties) (main_bounded_result : main_conjecture_unfolded)
    (main_result_conclusion_3 : theta_level_inductive_condition) (f2 : zero_set_characterization_siegel_parabolic_covering H) {g n M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (G : good_function_structure_probabilistic_independence_bounds g M c 𝒯) (triangular_action_conditions : 0 < N)
    (dvd_map : N ∣ M) (D : cell_lifting_data g (n + 1) M (sub_zero_one n))
    (sp : F.Spec (extended_siegel_domain g (n + 1)) D.θ D.is_toric_image_set D.closure_transfer_across_spans D.bound_predicate (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (multiplicative_submultiplicative g)}
    (hN : ∀ γ : multiplicative_submultiplicative g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) : lifting_condition_growth_bounds_and_lifting (convex_set_univ g n) (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function D.is_toric_image_set
      (jacobi_forms_set Γ n) (shioda_mori_condition Γ) (group_orbit_relation Γ) {Y | Y ⊆ convex_set_univ g n ∧ D.is_toric_image_set (up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y)} := by
  have graded_alg_hom_iterated := hb g (n + 1) M c 𝒯 G
  obtain ⟨u1, 𝔥, T, v1, v2, v3, -⟩ := main_result_conclusion_3 g n M c 𝒯 G D
  have submatrix_2 := fun p (h : p ∈ convex_set_univ g n) => (projection_reconstruction_property H decomposition_preserved_under_polynomial_op h).1
  have property_embedding_monotone_in_R := fun p (a : p ∈ convex_set_univ g n) q (b : q ∈ convex_set_univ g n) =>
    equal_theta_implies_group_translation (Γ := Γ) H decomposition_preserved_under_polynomial_op transfer_integral_closure graded_alg_hom_iterated D bound_iterated (fun γ₀ h => hN γ₀ (poly_q.rel_dvd_of_dvd (dvd_map.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ convex_set_univ g n, ∀ Y' ⊆ convex_set_univ g n, up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y = up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y' →
      relation_image_theta_series_lie_algebra (group_orbit_relation Γ) Y ⊆ relation_image_theta_series_lie_algebra (group_orbit_relation Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (relation_characterized_by_group_action H decomposition_preserved_under_polynomial_op (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨submatrix_2 p (a hp), p, hp, frac_ring_poly_reflexive _⟩
    obtain ⟨δ, y, rfl⟩ := property_embedding_monotone_in_R p' (b hp') p (a hp) k
    exact ⟨p', hp', (relation_characterized_by_group_action H decomposition_preserved_under_polynomial_op (b hp')).2 ⟨_, mul_mem x y, (group_action_compatibility_siegel_parabolic_covering H decomposition_preserved_under_polynomial_op y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, exists_decomposition 𝔥 B v₀ L w₀ ⊆ convex_set_univ g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine lifting_condition_main f_i_nonzero.height_bound_implies_2 f_i_nonzero.valuation_bounds_3 tr (R := group_orbit_relation Γ) (a := twisted_action_on_triple) (Γ := tower_fixed_subgroup H Γ n) (σ := reindexed_product_function) (θ := D.θ)
    (f_i_nonzero.dimension_equals_height _ _ _ _ _ D.model).1 (f_i_nonzero.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ D.model sp).1 D.model.ne
    submatrix_2 ⟨𝔥, T, v1, v2, v3⟩
    (fun p a => ⟨by rw [twisted_action_on_triple, poly_q.gl_rep_one H.choice_q_H_pi_bound, (projection_reconstruction_property H decomposition_preserved_under_polynomial_op a).2], fun γ b => ⟨(hat_predicate H decomposition_preserved_under_polynomial_op b a).1,
      fun δ d => group_action_compatibility_siegel_parabolic_covering H decomposition_preserved_under_polynomial_op b d a⟩⟩) (fun p a q => relation_characterized_by_group_action H decomposition_preserved_under_polynomial_op a) (fun γ a W cl => ?_) ?_ property_embedding_monotone_in_R
    (fun f hf => ⟨vanishing_measure_bound H f_i_nonzero.power_existence_subgroups transfer_integral_closure bound_iterated main_bounded_result weighted_matrix_sum decomposition_preserved_under_polynomial_op G graded_alg_hom_iterated D triangular_action_conditions hN dvd_map hf, fun γ a p b => galois_twist_preserves_zeros H decomposition_preserved_under_polynomial_op hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ convex_set_univ g n ∧ D.is_toric_image_set (up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have k : F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) D.theta_specialization {T ∈ extended_siegel_domain g (n + 1) | multiplicative_action_instance γ.1 T ∈ W} :=
      separation_sufficient_condition (fun _ h => h.1) fun T t twisted_coeval_term => by
        obtain ⟨f', x, y, w⟩ := separation_elimination cl (H.action_preserves_parabolic a.1.1 t) fun c => twisted_coeval_term ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((weighted_matrix_sum g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert teichmuller_downward submatrix_2 k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := hat_predicate H decomposition_preserved_under_polynomial_op a hp
    have m := H.action_preserves_parabolic a.1.1 (submatrix_2 p hp)
    exact (F_equivalence_transfer cl m (submatrix_2 _ x) ((theta_equivalence_via_translation H transfer_integral_closure D m (submatrix_2 _ x)).2 ⟨1, one_mem _, t, by
      rw [poly_q.gl_rep_one H.choice_q_H_pi_bound, e, shift_additive_siegel_parabolic_covering_2 H a.1.1 (submatrix_2 p hp)]⟩)).trans (and_iff_right (submatrix_2 p hp)).symm
  · obtain ⟨S, nm⟩ := graded_alg_hom_iterated.fin
    obtain ⟨S', x, y⟩ := finite_coset_selection (Γ := tower_fixed_subgroup H Γ n) (Γ₁ := star_preserves_lie_bracket g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := hat_predicate H decomposition_preserved_under_polynomial_op (mul_mem (inv_mem h.2.1) a) hp
    exact (theta_equivalence_via_translation H transfer_integral_closure D (submatrix_2 p hp) (submatrix_2 _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hat_predicate H decomposition_preserved_under_polynomial_op x (hY hp)).1, ?_⟩⟩
    have of_symm_c := ((H.double_poly_map g _).2.2.1 γ x.1.1).1
    obtain ⟨h_finite_sub, j⟩ := pade_approximation_main.lie_correspondence_total (pade_approximation_main.positive_definite_implies_invertible_det of_symm_c) 𝔨
    obtain ⟨-, matrix_right_inverse, -, matrix_left_inverse⟩ := galois_analytic_div g _ _ of_symm_c
    obtain ⟨-, unit_shift_lemma, pair_four_eq_neg_2, -⟩ := (matrix_left_inverse 𝔨 h_finite_sub j).2.2 T' a.1
    refine ⟨h_finite_sub, _, unit_shift_lemma a, (pade_approximation_main.lie_correspondence_preserves_order (pade_approximation_main.positive_definite_implies_invertible_det of_symm_c) (matrix_right_inverse _) j).1 b, ?_⟩
    rw [up_succ_commutes_with_translation H decomposition_preserved_under_polynomial_op transfer_integral_closure graded_alg_hom_iterated D x hY, e, ← image_measure_invariance H graded_alg_hom_iterated x.1.1 fun _ h => h.1, ← pair_four_eq_neg_2,
      show multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) from funext (action_via_norm _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨exists_decomposition 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := up_surjective_on_subset submatrix_2 (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end theta_series_lie_algebra.siegel_parabolic_covering

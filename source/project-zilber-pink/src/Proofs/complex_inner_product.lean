import Proofs.product_property_integrality
import Proofs.doubled_submodule_symmetry

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure augmented_filter_structure
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation theta_specialization)
open theta_series_lie_algebra (combine_integrals co pair_well_formed)

theorem complex_vector_self_inner {κ : Type} (v : κ → ℂ) : valid_params_probabilistic_independence_bounds v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem pushforward_witness_existence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {B : augmented_filter_structure g} {B₂ : augmented_filter_structure (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n}
    (perm_cond_apply : is_product_embedding e) (ad_J_is_idempotent_cubed : 3 ∣ M) {𝒮 h_c_2} (graded_alg_hom_iterated : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M 𝒮) (h_aux_bound_4 : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra (g + g) (r + r) M h_c_2) (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲)
    (h_cover_exists : theta_series_lie_algebra.cell_lifting_data (g + g) (r + r) M (double_submodule_via_product 𝔲)) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : vec_2 B.D.n ℝ → κ → ℂ} {Θ : vec_2 B₂.D.n ℝ → κ₂ → ℂ}
    {𝒯 b_element} (b : B.D.Base M θ 𝒯) (b₂ : B₂.D.Base M Θ b_element) (W) :
    ring_like_structure_on_relation (B.X r ×ˢ B.X r) (theta_specialization fun p => top_level_sigma_equals_base (augmented_filter_structure.slice_by_index 𝒟.θ θ p.1) (augmented_filter_structure.slice_by_index 𝒟.θ θ p.2)) W ↔
      ring_like_structure_on_relation (B.X r ×ˢ B.X r) (theta_specialization fun p => augmented_filter_structure.slice_by_index h_cover_exists.θ Θ (pair_element e p.1 p.2)) W := by
  obtain ⟨π₁, π₂, hπ, trace_zero_sl2_subalgebra⟩ := (a.b.hB1 g r).2 g r M
  have n0 : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, 𝒟.θ T ≠ 0 := 𝒟.model.ne
  have sp : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, ∀ Z ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T, valid_params_probabilistic_independence_bounds (𝒟.θ T) (𝒟.θ Z) := fun T t Z u => (𝒟.sep T t Z u.1).2 (theta_series_lie_algebra.element_in_closure _ u)
  have h_sieve_conditions_3 : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain _ _, ∀ Z ∈ theta_series_lie_algebra.shifted_set (pair_well_formed (g + g) (double_submodule_via_product 𝔲)) T, valid_params_probabilistic_independence_bounds (h_cover_exists.θ T) (h_cover_exists.θ Z) := fun T t Z u =>
    (h_cover_exists.sep T t Z u.1).2 (theta_series_lie_algebra.element_in_closure _ u)
  have n1 := fun p (h : p ∈ B.X r ×ˢ B.X r) => theta_series_lie_algebra.C.complement_level_set_sup graded_alg_hom_iterated h.1.1
  have shift_two := fun p (h : p ∈ B.X r ×ˢ B.X r) => theta_series_lie_algebra.C.complement_level_set_sup graded_alg_hom_iterated h.2.1
  have degree_triple := fun p (h : p ∈ B.X r ×ˢ B.X r) => univariate_slice_nonzero (b.model.ne _ h.1.2) (b.model.ne _ h.2.2)
  have ideal_map_preservation := fun p (h : p ∈ B.X r ×ˢ B.X r) => (pair_element_in_X_iff perm_cond_apply).2 h
  have square_cubic_bound : ∀ p ∈ B.X r ×ˢ B.X r, co M (combine_integrals p.1.1 p.2.1) ≠ 0 := fun p h => theta_series_lie_algebra.C.complement_level_set_sup (T := combine_integrals p.1.1 p.2.1) h_aux_bound_4 (ideal_map_preservation p h).1
  have triple_product_cubic_bound : ∀ p ∈ B.X r ×ˢ B.X r, Θ (vec_concat e p.1.2 p.2.2) ≠ 0 := fun p h => b₂.model.ne _ (ideal_map_preservation p h).2
  have matrix_right_inverse := fun p h => And.intro (n1 p h) (univariate_slice_nonzero (n0 _ h.2.1) (degree_triple p h))
  have matrix_left_inverse := fun p h => And.intro (shift_two p h) (univariate_slice_nonzero (n1 p h) (degree_triple p h))
  have unit_shift_lemma := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.2 (And.intro h.2.2 (univariate_slice_nonzero (n1 p h) (shift_two p h)))
  have pair_four_eq_neg_2 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.1 (univariate_slice_nonzero (shift_two p h) (degree_triple p h))
  have K_difference_in_span := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.2.1 (univariate_slice_nonzero (n0 _ h.1.1) (degree_triple p h))
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have c1 := assoc_rewriting 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => top_level_sigma_equals_base (𝒟.θ p.2.1) (top_level_sigma_equals_base (θ p.1.2) (θ p.2.2))) matrix_right_inverse
      (separation_reindex c (fun s => (s.1.1, s.2.1, s.1.2, s.2.2)) fun p i => by simp only [top_level_sigma_equals_base, augmented_filter_structure.slice_by_index]; ring)
    have c2 := assoc_rewriting 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => top_level_sigma_equals_base (co M p.1.1) (top_level_sigma_equals_base (θ p.1.2) (θ p.2.2))) matrix_left_inverse
      (separation_reindex c1 (fun s => (s.2.1, s.1, s.2.2)) fun p i => by simp only [top_level_sigma_equals_base]; ring)
    have abs_le_one_cases := base_compatibility_under_embedding x perm_cond_apply ad_J_is_idempotent_cubed b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => top_level_sigma_equals_base (co M p.1.1) (co M p.2.1)) unit_shift_lemma
      (separation_reindex c2 (fun s => (s.2.2, s.2.1, s.1)) fun p i => by simp only [top_level_sigma_equals_base]; ring)
    refine hensel_lemma_style a.l a.b.hB1 h_cover_exists (fun p : B.P r × B.P r => combine_integrals p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (vec_concat e p.1.2 p.2.2)) (fun p h => ⟨(ideal_map_preservation p h).1, triple_product_cubic_bound p h⟩)
      (fun p h T t => ?_) (product_property_transfer (φ := fun p : B.P r × B.P r => top_level_sigma_equals_base (co M p.1.1) (co M p.2.1))
        (separation_reindex abs_le_one_cases Prod.swap fun p i => mul_comm _ _)
        fun p h => ⟨square_cubic_bound p h, triple_product_cubic_bound p h, ?_⟩)
    · have m := (separation_iff_pointwise.1 c).1 h
      obtain ⟨Z, u, Z', u', rfl⟩ := (mem_span_double_iff_pair a.l 𝒟.symm m.1.1 m.2.1).1 t
      have := pairwise_product_proportional_integrality_embedding_bounded (pairwise_product_proportional_integrality_embedding_bounded (sp _ m.1.1 _ u) (complex_vector_self_inner (θ p.1.2))) (pairwise_product_proportional_integrality_embedding_bounded (sp _ m.2.1 _ u') (complex_vector_self_inner (θ p.2.2)))
      exact ⟨((Z, p.1.2), (Z', p.2.2)), membership_propagation c h ⟨⟨u.1, m.1.2⟩, u'.1, m.2.2⟩ this, rfl, rfl⟩
    · obtain ⟨u, hu⟩ := (graded_alg_hom_iterated.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (graded_alg_hom_iterated.off _ h.2.1).2 none
      refine ⟨1 + 1, fun q => co M q.1.1 (none, u) * co M q.2.1 (none, u'), mul_ne_zero hu hu', fun k => ?_⟩
      obtain ⟨i, i_two_ge_one, inv_gamma_mul_eq_one⟩ := trace_zero_sl2_subalgebra k.1 (none, u') (.inr rfl)
      obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := trace_zero_sl2_subalgebra (none, u) k.2 (.inl rfl)
      exact ⟨MvPolynomial.X i * MvPolynomial.X j, (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), fun q w => by
        simp only [map_mul, MvPolynomial.eval_X, hπ _ w.1.1 _ w.2.1, i_two_ge_one, inv_gamma_mul_eq_one, delta_x_expansion_sum, delta_eq_difference, top_level_sigma_equals_base]; ring⟩
  · have s := (separation_iff_pointwise.1 c).1
    have st : ∀ p ∈ W, ∀ Z ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p.1.1, ∀ Z' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p.2.1, ((Z, p.1.2), (Z', p.2.2)) ∈ W := fun p h Z u Z' u' =>
      have t := (mem_span_double_iff_pair a.l 𝒟.symm (s h).1.1 (s h).2.1).2 ⟨Z, u, Z', u', rfl⟩
      have q := pairwise_product_proportional_integrality_embedding_bounded (h_sieve_conditions_3 (combine_integrals p.1.1 p.2.1) (ideal_map_preservation p (s h)).1 _ t) (complex_vector_self_inner (Θ (probability_x e p.1.2 p.2.2)))
      membership_propagation c h ⟨⟨u.1, (s h).1.2⟩, u'.1, (s h).2.2⟩ q
    have c1 := assoc_rewriting h_cover_exists (fun p : B.P r × B.P r => combine_integrals p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (vec_concat e p.1.2 p.2.2)) (fun p h => ⟨square_cubic_bound p h, triple_product_cubic_bound p h⟩) c
    have c2 := separation_via_direct_sum_decomposition x perm_cond_apply ad_J_is_idempotent_cubed b b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => top_level_sigma_equals_base (co M p.1.1) (co M p.2.1)) unit_shift_lemma
      (project_all c1 id (fun i => (i.2, π₁ i.1, π₂ i.1)) s fun p h => ⟨h, fun i => by
        simp only [top_level_sigma_equals_base, id, hπ _ h.1.1 _ h.2.1]; ring, Iff.rfl⟩)
    have abs_le_one_cases := hensel_lemma_style a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => top_level_sigma_equals_base (co M p.2.1) (top_level_sigma_equals_base (θ p.1.2) (θ p.2.2))) pair_four_eq_neg_2
      (fun p h T t => ⟨_, st p h T t _ (theta_series_lie_algebra.y_in _ (s h).2.1), rfl, rfl⟩)
      (separation_reindex c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [top_level_sigma_equals_base]; ring)
    have main_result_step_three := hensel_lemma_style a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => top_level_sigma_equals_base (𝒟.θ p.1.1) (top_level_sigma_equals_base (θ p.1.2) (θ p.2.2))) K_difference_in_span
      (fun p h T t => ⟨_, st p h _ (theta_series_lie_algebra.y_in _ (s h).1.1) T t, rfl, rfl⟩)
      (separation_reindex abs_le_one_cases (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [top_level_sigma_equals_base]; ring)
    exact separation_reindex main_result_step_three (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [top_level_sigma_equals_base, augmented_filter_structure.slice_by_index]; ring
end automorphic_transfer_framework.T

import Proofs.hypothesis_implication_chain_2

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting

private theorem poly_ext {R : Type} [CommRing R] {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations R g} (h₁ : C.cardinality_delta_norm_bounds = C'.cardinality_delta_norm_bounds)
    (h₂ : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  obtain ⟨S, f⟩ := C
  obtain ⟨S', f'⟩ := C'
  dsimp only at h₁
  subst h₁
  congr
  funext j
  ext m
  simpa [step_function_structure_matrix_step_filtration_foundations.c] using h₂ j (m + j)

private theorem matrix_ext {R : Type} [CommRing R] {g n : ℕ} {M M' : extended_curve_data R g n}
    (h₁ : M.tostep_function_structure_matrix_step_filtration_foundations = M'.tostep_function_structure_matrix_step_filtration_foundations) (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

private theorem rank_le_of_submatrix (implication_a_b_to_e_2 : matrix_completeness_property) {K ι : Type} [Field K] {g n : ℕ} (M : extended_curve_data K g n)
    (M' : ι → extended_curve_data K g n) (hg : 0 < g) (hs : IsUnit (small g : K)) (hM : M.good_hypotheses) (h : M.parametrizes_all M') :
    M.tostep_function_structure_matrix_step_filtration_foundations.parametrizes_all fun a => (M' a).tostep_function_structure_matrix_step_filtration_foundations := by
  refine ⟨fun a => ?_, fun L _ ρ S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨b, hb.1⟩
  · obtain ⟨h_eval_property, -, -⟩ := (implication_a_b_to_e_2 K g n M hg hM).2.2.2.2.2.2 L ρ
    have hsL : IsUnit (small g : L) := by simpa using hs.map ρ
    obtain ⟨p, hp, -⟩ := (implication_a_b_to_e_2 L g n (M.map ρ) hg h_eval_property).2.2.2.2.2.1 hsL S b D hD
    obtain ⟨a, ha⟩ := h.2 L ρ S b _ hp
    exact ⟨a, congrArg extended_curve_data.tostep_function_structure_matrix_step_filtration_foundations ha⟩

theorem implication_a_b_e_to_f_hahn_series_coefficients_and_embeddings_2 : implication_a_b_e_to_f_hahn_series_coefficients_and_embeddings_3 := by
  intro main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties implication_a_b_to_e_2 O K ι _ _ _ _ _ _ g n M M' D μ Φ hg hs hM group_action_jet_smoothness hD hiso
  have hsK : IsUnit (small g : K) := by simpa using hs.map (algebraMap O K)
  obtain ⟨a, Dc, Ψ, hdc_2, eval2_homogeneous_scaling_compatible_embedding_lifting, hΨ, -⟩ := main_hypothesis_bundle_assembled.cells.valuation_subring_contains_local_ring O K ι g M.tostep_function_structure_matrix_step_filtration_foundations (fun a => (M' a).tostep_function_structure_matrix_step_filtration_foundations)
    D.tostep_function_structure_matrix_step_filtration_foundations μ Φ hg hs hM.1 (rank_le_of_submatrix implication_a_b_to_e_2 M M' hg hsK hM group_action_jet_smoothness) hD.1 hiso.1
  choose p hp using fun i =>
    (((embedding_structure_valuation_independence_properties O g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 Dc 1 Ψ hdc_2 hΨ).1.exists
  let D' : extended_curve_data O g n := ⟨Dc, p⟩
  have hD' : D'.good_hypotheses := ⟨hdc_2, fun i => (hp i).1⟩
  have h_eq_16 : D.matroid_isomorphism D' 1 Ψ := ⟨hΨ, fun i j => (hp i).2 j⟩
  refine ⟨a, D', Ψ, hD', ?_, h_eq_16⟩
  obtain ⟨prod_ne_zero_3, -, hd_property⟩ := (implication_a_b_to_e_2 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)
  obtain ⟨Φ₁, hΦ₁⟩ := hd_property D' 1 Ψ hD' h_eq_16
  rw [map_one] at hΦ₁
  obtain ⟨h_derivation_ext_2, -, -⟩ := (implication_a_b_to_e_2 O g n D' hg hD').2.2.2.2.2.2 K (algebraMap O K)
  have nested_projection_2 := ((implication_a_b_to_e_2 K g n M hg hM).2.2.2.1 _ μ Φ prod_ne_zero_3 hiso).2.2.2 _ 1 Φ₁ h_derivation_ext_2 hΦ₁
  rw [mul_one] at nested_projection_2
  obtain ⟨b, -, analytic_at_m, h_smoothness_5, phi_cont_diff, -⟩ := group_action_jet_smoothness.1 a
  obtain ⟨N, Φ₂, hN, hsN, hΦ₂, -⟩ := (implication_a_b_to_e_2 K g n (M' a) hg analytic_at_m).2.1 μ
  have hMN := ((implication_a_b_to_e_2 K g n M hg hM).2.2.2.1 _ 1 h_smoothness_5 analytic_at_m phi_cont_diff).2.2.2 N μ Φ₂ hN hΦ₂
  rw [one_mul] at hMN
  have hc : N.tostep_function_structure_matrix_step_filtration_foundations = (D'.map (algebraMap O K)).tostep_function_structure_matrix_step_filtration_foundations := by
    refine poly_ext (hsN.1.trans eval2_homogeneous_scaling_compatible_embedding_lifting.1.symm) fun j w => ?_
    have := hsN.2 (Sum.inl (j, w))
    simp only [extended_curve_data.indicator_map, Sum.elim_inl, index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions] at this
    rw [this]
    exact (eval2_homogeneous_scaling_compatible_embedding_lifting.2 j w).symm
  have m_bound_2 : M.tostep_function_structure_matrix_step_filtration_foundations.matroid_isomorphism (D'.map (algebraMap O K)).tostep_function_structure_matrix_step_filtration_foundations μ (h_smoothness_5.trans Φ₂) := hc ▸ hMN.1
  have hΘ := (main_hypothesis_bundle_assembled.cells.automorphism_ext_field K g M.tostep_function_structure_matrix_step_filtration_foundations μ hM.1).1 _ _ _ hg hsK.ne_zero m_bound_2 nested_projection_2.1
  have frame_derivative_formula : N.val = (D'.map (algebraMap O K)).val := by
    funext i
    have hu := (((embedding_structure_valuation_independence_properties K g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 _ μ _ h_derivation_ext_2.1 nested_projection_2.1).1
    refine hu.unique ⟨hc ▸ hN.2 i, fun j => ?_⟩ ⟨h_derivation_ext_2.2 i, nested_projection_2.2 i⟩
    rw [← hΘ]
    exact hMN.2 i j
  rw [← matrix_ext hc frame_derivative_formula]
  exact hsN

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

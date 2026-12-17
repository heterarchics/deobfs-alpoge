import Proofs.adic_valuation_chain

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
open coefficient_bundle

variable {R : Type} [CommRing R] {g : ℕ}

private lemma step_function_structure_matrix_step_filtration_foundations.scale_constraints.unique_2 {C C' C'' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} (h' : C.scale_constraints μ C')
    (h'' : C.scale_constraints μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨h_in_radical, h_constant_bound⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext n
    have h1 := hc' j (n + j)
    have h2 := h_constant_bound j (n + j)
    simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' h_in_radical
  subst hf
  rw [hg', h_in_radical]

private lemma step_function_structure_matrix_step_filtration_foundations.matroid_isomorphism.smooth_ring_implies_property (cells : pair_with_step_bound) {C D : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hD : D.good_hypotheses)
    {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.matroid_isomorphism D μ Φ) (hd : C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R)) :
    D.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R) := by
  intro L _ _ ρ
  refine ⟨fun _ => ?_, fun _ => ⟨(), by simp⟩⟩
  obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((cells.height_with_iff.jacobian_groupoid_props R).2 μ).2 Φ hiso.1).2.2.1 L ρ
  have i1_heq_i2 := ((cells.height_with_iff.ring_span_char R g C hC).2.2.2.2.2.1 L ρ).2.2.2.2 D μ Φ Φ' hD hiso diagonalize_cover_result hcomm
  have hic : IsIntegrallyClosed (C.map ρ).ring := (hd L ρ).1 ⟨(), by simp⟩
  rw [← i1_heq_i2.2]
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (C.map ρ).ring).toRingEquiv

private lemma step_function_structure_matrix_step_filtration_foundations.map_map_composition_hahn_series_coefficients_and_embeddings {R' R'' : Type} [CommRing R'] [CommRing R''] (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R')
    (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map]

private lemma step_function_structure_matrix_step_filtration_foundations.map_to_field_not_degenerate (cells : pair_with_step_bound) {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g) (hC : C.good_hypotheses)
    (hd : C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R)) (L : Type) [Field L] (ρ : R →+* L) : ¬ (C.map ρ).axiomatic_witness_structure := by
  intro ht_result
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  have frame_derivative_formula : (C.map ρ).good_hypotheses := ((cells.height_with_iff.ring_span_char R g C hC).2.2.2.2.2.1 L ρ).1
  have hv' : (C.map (ι.comp ρ)).good_hypotheses :=
    ((cells.height_with_iff.ring_span_char R g C hC).2.2.2.2.2.1 _ (ι.comp ρ)).1
  have h_finrank_bound : (C.map (ι.comp ρ)).axiomatic_witness_structure := by
    rw [← step_function_structure_matrix_step_filtration_foundations.map_map_composition_hahn_series_coefficients_and_embeddings]
    exact (cells.integrally_closed_curve L g (C.map ρ) hg frame_derivative_formula).2.2.2 _ ι ht_result
  have hic : IsIntegrallyClosed (C.map (ι.comp ρ)).ring := (hd _ (ι.comp ρ)).1 ⟨(), by simp⟩
  exact (cells.integrally_closed_curve _ g _ hg hv').1 h_finrank_bound hic

private lemma step_function_structure_matrix_step_filtration_foundations.valid_transition.loc_scale (cells : pair_with_step_bound) {C D C' D' : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {μ : Rˣ}
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hC' : C.scale_constraints μ C') (hD' : D.scale_constraints μ D')
    (hs : C.valid_transition S b D) : ∃ b', C'.valid_transition S b' D' := by
  obtain ⟨⟨corollary_Q, h_etale_chart_2, h_last_hyp_4, Φ, hiso, bilinear_form_neg_left⟩, hN, det_ratio_eq⟩ := hs
  obtain ⟨C₁, elliptic_curve_polynomial_map, -, hC₁, h_is_iso_3, forall_degree_cond, -, -, -⟩ := (cells.height_with_iff.ring_span_char R g C hC).2.2.2.2.1 μ
  obtain ⟨D₁, graded_ideal_gen, h_d1_property, obtain_extra, h_last_22, h_nat_degree_le, h_divisor_bound_3, h_nonneg_product_9, -⟩ :=
    (cells.height_with_iff.ring_span_char R g D h_etale_chart_2).2.2.2.2.1 μ
  obtain rfl := step_function_structure_matrix_step_filtration_foundations.scale_constraints.unique_2 hC' hC₁
  obtain rfl := step_function_structure_matrix_step_filtration_foundations.scale_constraints.unique_2 hD' obtain_extra
  have h_closed_bound := cells.height_with_iff.jacobian_groupoid_props R
  have hsymm := ((h_closed_bound.2 μ).2 elliptic_curve_polynomial_map h_is_iso_3.1).1
  have h1 := ((h_closed_bound.2 1).2 Φ hiso.1).2.1 μ graded_ideal_gen h_last_22.1
  have h2 := ((h_closed_bound.2 μ⁻¹).2 elliptic_curve_polynomial_map.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩), Ψ (r • y) = r • Ψ y := fun Ψ r y => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [← h]
    exact Ψ.commutes r
  have hf : ∀ j, C'.f j = (μ : R) ^ j • elliptic_curve_polynomial_map (C.f j) := by
    intro j
    ext n
    have h := hC'.2 j (n + j)
    simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at h
    rw [h, HahnSeries.coeff_smul, forall_degree_cond, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have bilinear_form_neg_right : C'.snd_via_image (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • elliptic_curve_polynomial_map (C.snd_via_image b) := by
    simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, hf, map_add, map_sum, aeval_homogeneous_scaling_span_integrality_transcendence, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, h_d1_property, ?_, elliptic_curve_polynomial_map.symm.trans (Φ.trans graded_ideal_gen), ⟨h2, ?_⟩, ?_⟩, h_nonneg_product_9 hN, ?_⟩⟩
  · simp [corollary_Q h (hC'.1 ▸ hh)]
  · rw [hD'.1, h_last_hyp_4]
  · rw [← h_last_22.2, ← hiso.2, ← h_is_iso_3.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  · rw [bilinear_form_neg_right, AlgEquiv.trans_apply, AlgEquiv.trans_apply, aeval_homogeneous_scaling_span_integrality_transcendence, AlgEquiv.symm_apply_apply,
      aeval_homogeneous_scaling_span_integrality_transcendence, bilinear_form_neg_left, aeval_homogeneous_scaling_span_integrality_transcendence]
    ext n
    rw [HahnSeries.coeff_smul, h_nat_degree_le, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  · rw [h_divisor_bound_3]
    exact det_ratio_eq

theorem main_result_34 : pair_step_bound_implies_frame_scaling_properties := by
  intro cells R _ g C D hg hC
  exact ⟨fun _ _ _ _ _ hC' hD' hs => step_function_structure_matrix_step_filtration_foundations.valid_transition.loc_scale cells hC hC' hD' hs,
    fun _ _ hD hiso hd => step_function_structure_matrix_step_filtration_foundations.matroid_isomorphism.smooth_ring_implies_property cells hC hD hiso hd,
    fun hd L _ ρ => step_function_structure_matrix_step_filtration_foundations.map_to_field_not_degenerate cells hg hC hd L ρ⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure

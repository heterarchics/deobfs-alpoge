import Proofs.hypothesis_implication_chain_2

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting coefficient_bundle

variable {R : Type} [CommRing R] {g n : ℕ}

private lemma eval_neg_smul (p : ℕ → R) (a : R) (y : R⸨X⸩) : gen_element_of_index_schanuel_main_existence p (a • y) = a * gen_element_of_index_schanuel_main_existence p y := by
  have hfin : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
    refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset fun l hl => ?_
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra hlt
    apply hl
    rw [HahnSeries.coeff_eq_zero_of_lt_order, zero_mul]
    omega
  simp only [gen_element_of_index_schanuel_main_existence, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ _ hfin).symm

private lemma invariance_under_scaling {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (p : ℕ → R) (y : R⸨X⸩) :
    gen_element_of_index_schanuel_main_existence (fun j => (μ : R) ^ j * p j) (σ y) = gen_element_of_index_schanuel_main_existence p y := by
  simp only [gen_element_of_index_schanuel_main_existence, hσ]
  refine finsum_congr fun l => ?_
  have h : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * (μ : R) ^ l = 1 := by
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h

private lemma step_function_structure_matrix_step_filtration_foundations.scale_constraints.box_f_component {C C' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.scale_constraints μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (j : ℕ) : C'.f j = (μ : R) ^ j • σ (C.f j) := by
  ext k
  have h := h.2 j (k + j)
  simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at h
  rw [h, HahnSeries.coeff_smul, hσ, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]
  ring

private lemma equivalence_preserves_hahn_series_coefficients_and_embeddings_2 {C C' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.scale_constraints μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) {p : ℕ → R} (hp : is_cone_point C p) :
    is_cone_point C' (fun j => (μ : R) ^ j * p j) := by
  refine ⟨by simp [hp.1], fun j hj => by show (μ : R) ^ j * p j = 0; rw [hp.2.1 j (h.1 ▸ hj), mul_zero], fun a b => ?_⟩
  rw [step_function_structure_matrix_step_filtration_foundations.scale_constraints.box_f_component h hσ a, step_function_structure_matrix_step_filtration_foundations.scale_constraints.box_f_component h hσ b, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul]
  have hm : HahnSeries.C ((μ : R) ^ a) * σ (C.f a) * (HahnSeries.C ((μ : R) ^ b) * σ (C.f b)) =
      HahnSeries.C ((μ : R) ^ a * (μ : R) ^ b) * σ (C.f a * C.f b) := by
    rw [map_mul, map_mul]
    ring
  rw [hm, HahnSeries.C_mul_eq_smul, eval_neg_smul, invariance_under_scaling hσ, ← hp.2.2 a b]
  ring

private lemma extended_curve_data.matrix_equivalence_characterization {M M' : extended_curve_data R g n} {μ : Rˣ} :
    M.scale_constraints μ M' ↔ M.tostep_function_structure_matrix_step_filtration_foundations.scale_constraints μ M'.tostep_function_structure_matrix_step_filtration_foundations ∧ ∀ i j, M'.val i j = (μ : R) ^ j * M.val i j := by
  constructor
  · rintro ⟨hg, he⟩
    refine ⟨⟨hg, fun j w => he (Sum.inl (j, w))⟩, fun i j => ?_⟩
    simpa [extended_curve_data.indicator_map, index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions] using he (Sum.inr (i, j))
  · rintro ⟨⟨hg, hc⟩, frame_derivative_formula⟩
    refine ⟨hg, ?_⟩
    rintro (⟨j, w⟩ | ⟨i, j⟩)
    · exact hc j w
    · simpa [extended_curve_data.indicator_map, index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions] using frame_derivative_formula i j

private lemma step_function_structure_matrix_step_filtration_foundations.scale_constraints.unique_2 {C C' C'' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} (h' : C.scale_constraints μ C')
    (h'' : C.scale_constraints μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨h_in_radical, h_constant_bound⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext k
    have h1 := hc' j (k + j)
    have h2 := h_constant_bound j (k + j)
    simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' h_in_radical
  subst hf
  rw [hg', h_in_radical]

private lemma extended_curve_data.scale_constraints.unique_2 {M M' M'' : extended_curve_data R g n} {μ : Rˣ} (h' : M.scale_constraints μ M')
    (h'' : M.scale_constraints μ M'') : M' = M'' := by
  obtain ⟨C', v'⟩ := M'
  obtain ⟨C'', v''⟩ := M''
  rw [extended_curve_data.matrix_equivalence_characterization] at h' h''
  have hc : C' = C'' := step_function_structure_matrix_step_filtration_foundations.scale_constraints.unique_2 h'.1 h''.1
  subst hc
  have frame_derivative_formula : v' = v'' := by
    funext i j
    exact (h'.2 i j).trans (h''.2 i j).symm
  subst frame_derivative_formula
  rfl

private lemma smul_pow_distributes (a : R) (x : R⸨X⸩) (j : ℕ) : (a • x) ^ j = a ^ j • x ^ j := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_pow, map_pow]

private lemma subalgebra_smul_mem_hahn_series_coefficients_and_embeddings (A : Subalgebra R R⸨X⸩) (a : R) {x : R⸨X⸩} (hx : x ∈ A) : a • x ∈ A := by
  rw [← HahnSeries.C_mul_eq_smul]
  refine A.mul_mem ?_ hx
  have h : (algebraMap R R⸨X⸩ a) = HahnSeries.C a := by
    rw [HahnSeries.algebraMap_apply']
    simp
  exact h ▸ A.algebraMap_mem a

private lemma extended_curve_data.alg_equiv_refl_identity (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M : extended_curve_data R g n} (hM : M.good_hypotheses) :
    M.matroid_isomorphism M 1 AlgEquiv.refl := by
  refine ⟨⟨(cells.height_with_iff.jacobian_groupoid_props R).1, ?_⟩, fun i j => ?_⟩
  · ext y
    simp
  · exact (((pl R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)).2.1 j).symm

private lemma extended_curve_data.unique_threshold_index (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M : extended_curve_data R g n} (hM : M.good_hypotheses) (μ : Rˣ) :
    ∃ M' Φ, M'.good_hypotheses ∧ M.scale_constraints μ M' ∧ M.matroid_isomorphism M' μ Φ ∧ ∀ S, M.period_matrix_structure S → M'.period_matrix_structure S := by
  obtain ⟨C', Φ, hC', eval2_homogeneous_scaling_compatible_embedding_lifting, hiso, hΦ, -, hN, hE⟩ := (cells.height_with_iff.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2.1 μ
  have frame_derivative_formula : (⟨C', fun i j => (μ : R) ^ j * M.val i j⟩ : extended_curve_data R g n).good_hypotheses :=
    ⟨hC', fun i => equivalence_preserves_hahn_series_coefficients_and_embeddings_2 eval2_homogeneous_scaling_compatible_embedding_lifting hΦ (hM.2 i)⟩
  refine ⟨⟨C', fun i j => (μ : R) ^ j * M.val i j⟩, Φ, frame_derivative_formula, extended_curve_data.matrix_equivalence_characterization.2 ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, fun _ _ => rfl⟩,
    ⟨hiso, fun i j => ?_⟩, fun S hS => ⟨⟨hC', hE hS.1.2.1, hN hS.1.2.2.1, eval2_homogeneous_scaling_compatible_embedding_lifting.1.trans hS.1.2.2.2⟩, frame_derivative_formula⟩⟩
  change M.val i j = gen_element_of_index_schanuel_main_existence (fun j => (μ : R) ^ j * M.val i j) (Φ (M.f j))
  rw [invariance_under_scaling hΦ]
  exact (((pl R g _ hM.1).2 _ (hM.2 i)).2.1 j).symm

private lemma extended_curve_data.matroid_isomorphism.symm (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M D : extended_curve_data R g n} (hM : M.good_hypotheses)
    (hD : D.good_hypotheses) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.matroid_isomorphism D μ Φ) : D.matroid_isomorphism M μ⁻¹ Φ.symm := by
  refine ⟨⟨(((cells.height_with_iff.jacobian_groupoid_props R).2 μ).2 Φ h.1.1).1, ?_⟩, fun i j => ?_⟩
  · rw [← h.1.2, Subalgebra.map_map]
    ext y
    simp
  · have hy : Φ.symm (D.f j) ∈ M.ring := by
      have hf : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← h.1.2] at hf
      obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hf
      have : x = Φ.symm (D.f j) := by
        rw [← hxe]
        simp
      exact this ▸ hx
    have hF := (((pl R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.tostep_function_structure_matrix_step_filtration_foundations μ Φ hD.1 h.1).2
      (D.val i) (hD.2 i) (h.2 i) _ hy
    rw [hF, AlgEquiv.apply_symm_apply, ((pl R g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.1 j]

private lemma extended_curve_data.matroid_isomorphism.field_condition_implies (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M D : extended_curve_data R g n} (hM : M.good_hypotheses)
    (hD : D.good_hypotheses) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.matroid_isomorphism D μ Φ) (hg : M.degree_preservation_with_transcendental) : D.degree_preservation_with_transcendental := by
  intro L _ _ ρ
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨(), by simp⟩⟩
  · obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((cells.height_with_iff.jacobian_groupoid_props R).2 μ).2 Φ h.1.1).2.2.1 L ρ
    have i1_heq_i2 := ((cells.height_with_iff.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2.2.1 L ρ).2.2.2.2 D.tostep_function_structure_matrix_step_filtration_foundations μ Φ Φ'
      hD.1 h.1 diagonalize_cover_result hcomm
    have hic : IsIntegrallyClosed (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ).ring := ((hg L ρ).1 ⟨(), by simp⟩).1
    change IsIntegrallyClosed (D.tostep_function_structure_matrix_step_filtration_foundations.map ρ).ring
    rw [← i1_heq_i2.2]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ).ring).toRingEquiv
  · intro i j hij
    have hinj : Function.Injective (M.map ρ).val := ((hg L ρ).1 ⟨(), by simp⟩).2
    apply hinj
    change ρ ∘ M.val i = ρ ∘ M.val j
    change ρ ∘ D.val i = ρ ∘ D.val j at hij
    funext k
    simp only [Function.comp_apply, h.2 i k, h.2 j k]
    rw [← ((pl R g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ |>.2,
      ← ((pl R g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val j) (hD.2 j)).2.2.2.2.1 L ρ |>.2, hij]

private lemma extended_curve_data.matroid_isomorphism.bad_locus (pl : embedding_structure_sieve_bilinear_intersection_axioms) {M D : extended_curve_data R g n} (hM : M.good_hypotheses)
    (hD : D.good_hypotheses) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.matroid_isomorphism D μ Φ) (hb : M.axiomatic_witness_structure) : D.axiomatic_witness_structure := by
  obtain ⟨T, hT, hsn_consequence⟩ := hb
  have hc := h.1.1 (-1) T (fun m hm => hT.2 m (by simpa using hm))
  refine ⟨(μ : R) • Φ T, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · have h1 : (-((1 : ℕ) : ℤ)) = -1 := by simp
    rw [HahnSeries.coeff_smul, h1, hc.2, smul_eq_mul, show T.coeff (-1) = 1 by simpa using hT.1, mul_one,
      ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one]
  · rw [HahnSeries.coeff_smul, hc.1 m (by simpa using hm), smul_zero]
  · rw [smul_pow_distributes, ← map_pow]
    refine subalgebra_smul_mem_hahn_series_coefficients_and_embeddings _ _ ?_
    rw [← h.1.2]
    exact Subalgebra.mem_map.2 ⟨_, (hsn_consequence j hj).1, rfl⟩
  · rw [smul_pow_distributes, ← map_pow, eval_neg_smul,
      ← (((pl R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.tostep_function_structure_matrix_step_filtration_foundations μ Φ hD.1 h.1).2
        (D.val i) (hD.2 i) (h.2 i) _ (hsn_consequence j hj).1, (hsn_consequence j hj).2 i, mul_zero]

private lemma extended_curve_data.matroid_isomorphism.trans (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M D D' : extended_curve_data R g n}
    (hD : D.good_hypotheses) (hD' : D'.good_hypotheses) {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.matroid_isomorphism D μ Φ) (h' : D.matroid_isomorphism D' ν Ψ) :
    M.matroid_isomorphism D' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨⟨(((cells.height_with_iff.jacobian_groupoid_props R).2 μ).2 Φ h.1.1).2.1 ν Ψ h'.1.1, ?_⟩, fun i j => ?_⟩
  · rw [← h'.1.2, ← h.1.2, Subalgebra.map_map]
    congr 1
  · have hy : Φ (M.f j) ∈ D.ring := by
      rw [← h.1.2]
      exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
    rw [h.2 i j, AlgEquiv.trans_apply]
    exact (((pl R g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 D'.tostep_function_structure_matrix_step_filtration_foundations ν Ψ hD'.1 h'.1).2
      (D'.val i) (hD'.2 i) (h'.2 i) _ hy

private lemma alg_equiv_smul (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩) : Ψ (r • y) = r • Ψ y := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
  congr 1
  have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [← h]
  exact Ψ.commutes r

private lemma extended_curve_data.valid_transition.loc_scale (cells : pair_with_step_bound) {M M' D D' : extended_curve_data R g n} (hM : M.good_hypotheses)
    {μ : Rˣ} {S : Finset ℕ} {b : Fin (2 * g) → R} (hM' : M.scale_constraints μ M') (hD' : D.scale_constraints μ D')
    (hs : M.valid_transition S b D) : ∃ b', M'.valid_transition S b' D' := by
  obtain ⟨⟨⟨corollary_Q, -, h_last_hyp_4, -⟩, hN, det_ratio_eq⟩, h_etale_chart_2, Φ, ⟨hiso, complex_sign_to_zmod2⟩, bilinear_form_neg_left⟩ := hs
  rw [extended_curve_data.matrix_equivalence_characterization] at hM' hD'
  obtain ⟨C₁, elliptic_curve_polynomial_map, -, hC₁, h_is_iso_3, forall_degree_cond, -, -, -⟩ := (cells.height_with_iff.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2.1 μ
  obtain ⟨D₁, graded_ideal_gen, h_d1_property, obtain_extra, h_last_22, h_nat_degree_le, h_divisor_bound_3, h_nonneg_product_9, -⟩ :=
    (cells.height_with_iff.ring_span_char R g D.tostep_function_structure_matrix_step_filtration_foundations h_etale_chart_2.1).2.2.2.2.1 μ
  obtain rfl := step_function_structure_matrix_step_filtration_foundations.scale_constraints.unique_2 hM'.1 hC₁
  obtain rfl := step_function_structure_matrix_step_filtration_foundations.scale_constraints.unique_2 hD'.1 obtain_extra
  have h_closed_bound := cells.height_with_iff.jacobian_groupoid_props R
  have hsymm := ((h_closed_bound.2 μ).2 elliptic_curve_polynomial_map h_is_iso_3.1).1
  have h1 := ((h_closed_bound.2 1).2 Φ hiso.1).2.1 μ graded_ideal_gen h_last_22.1
  have h2 := ((h_closed_bound.2 μ⁻¹).2 elliptic_curve_polynomial_map.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hf := step_function_structure_matrix_step_filtration_foundations.scale_constraints.box_f_component hM'.1 forall_degree_cond
  have h_eval_sum_in_a : ∀ i, D'.val i = fun j => (μ : R) ^ j * D.val i j := fun i => funext (hD'.2 i)
  have bilinear_form_neg_right : M'.snd_via_image (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • elliptic_curve_polynomial_map (M.snd_via_image b) := by
    simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, hf, map_add, map_sum, alg_equiv_smul, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  have mv_poly_bounded : M'.ring.map (elliptic_curve_polynomial_map.symm.trans (Φ.trans graded_ideal_gen) : R⸨X⸩ →ₐ[R] R⸨X⸩) = D'.ring := by
    rw [← h_last_22.2, ← hiso.2, ← h_is_iso_3.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  have lift_seq_eq : (elliptic_curve_polynomial_map.symm.trans (Φ.trans graded_ideal_gen)) (M'.snd_via_image fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [bilinear_form_neg_right, AlgEquiv.trans_apply, AlgEquiv.trans_apply, alg_equiv_smul, AlgEquiv.symm_apply_apply,
      alg_equiv_smul, bilinear_form_neg_left, alg_equiv_smul]
    ext k
    rw [HahnSeries.coeff_smul, h_nat_degree_le, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  have h_scaling_3 : D'.good_hypotheses := ⟨h_d1_property, fun i => by rw [h_eval_sum_in_a i]; exact equivalence_preserves_hahn_series_coefficients_and_embeddings_2 hD'.1 h_nat_degree_le (h_etale_chart_2.2 i)⟩
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, h_d1_property, by rw [hD'.1.1, h_last_hyp_4], elliptic_curve_polynomial_map.symm.trans (Φ.trans graded_ideal_gen), ⟨h2, mv_poly_bounded⟩, lift_seq_eq⟩, h_nonneg_product_9 hN,
      by rw [h_divisor_bound_3]; exact det_ratio_eq⟩, h_scaling_3, elliptic_curve_polynomial_map.symm.trans (Φ.trans graded_ideal_gen), ⟨⟨h2, mv_poly_bounded⟩, fun i j => ?_⟩, lift_seq_eq⟩
  · simp [corollary_Q h (hM'.1.1 ▸ hh)]
  · rw [hM'.2 i j, hf j, AlgEquiv.trans_apply, AlgEquiv.trans_apply, alg_equiv_smul, AlgEquiv.symm_apply_apply,
      alg_equiv_smul, alg_equiv_smul, h_eval_sum_in_a i, eval_neg_smul, invariance_under_scaling h_nat_degree_le, ← complex_sign_to_zmod2 i j]

private lemma extended_curve_data.unique_extension (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M : extended_curve_data R g n} (hg : 0 < g)
    (hM : M.good_hypotheses) (hs : IsUnit (small g : R)) {S : Finset ℕ} {b : Fin (2 * g) → R} {C' : step_function_structure_matrix_step_filtration_foundations R g}
    (hC : M.tostep_function_structure_matrix_step_filtration_foundations.valid_transition S b C') : ∃! p, M.valid_transition S b ⟨C', p⟩ := by
  obtain ⟨combined_geometry_hyp, hMp⟩ := hM
  have hC' := hC
  obtain ⟨⟨-, h_proportionality, -, equiv_lift_commute, h_last_component_22, h_fn_ne_zero⟩, -, -⟩ := hC'
  have h2g : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h_closed_bound := cells.height_with_iff.jacobian_groupoid_props R
  have hsymm := (((h_closed_bound.2 1).2 equiv_lift_commute h_last_component_22.1).1)
  have hmonic : leading_term_at_k (2 * g) (M.snd_via_image b) := by
    have hy : M.snd_via_image b = equiv_lift_commute.symm (single (-(2 * g : ℕ) : ℤ) 1) := by
      rw [← h_fn_ne_zero, AlgEquiv.symm_apply_apply]
    have hz : ∀ m < (-(2 * g : ℕ) : ℤ), (single (-(2 * g : ℕ) : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
      simp only [HahnSeries.coeff_single]
      split_ifs with h
      · omega
      · rfl
    have h1 := hsymm _ _ hz
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hy, h1.2]
      simp
    · rw [hy]
      exact h1.1 m hm
  obtain ⟨localization_lift, -, huniq⟩ := cells.height_with_iff.root R (2 * g) (M.snd_via_image b) (by omega) h2g hmonic
  have existence_special_eigenvector := fun i => ((pl R g M.tostep_function_structure_matrix_step_filtration_foundations combined_geometry_hyp).2 (M.val i) (hMp i)).2.2.2.2.2 C' 1 equiv_lift_commute h_proportionality h_last_component_22
  choose p hp hpu using fun i => (existence_special_eigenvector i).1
  refine ⟨p, ⟨hC, ⟨h_proportionality, fun i => (hp i).1⟩, equiv_lift_commute, ⟨h_last_component_22, fun i j => (hp i).2 j⟩, h_fn_ne_zero⟩, ?_⟩
  rintro q ⟨-, hqv, f_power_series, h_last_cond_2, h_q_condition⟩
  have e1 := huniq f_power_series ⟨h_last_cond_2.1.1, h_q_condition⟩
  have e0 := huniq equiv_lift_commute ⟨h_last_component_22.1, h_fn_ne_zero⟩
  have e : f_power_series = equiv_lift_commute := e1.trans e0.symm
  subst e
  funext i
  exact hpu i (q i) ⟨hqv.2 i, h_last_cond_2.2 i⟩

private lemma extended_curve_data.matroid_isomorphism.map (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M D : extended_curve_data R g n} (hM : M.good_hypotheses)
    (hD : D.good_hypotheses) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.matroid_isomorphism D μ Φ) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (M.map ρ).matroid_isomorphism (D.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨combined_geometry_hyp, -⟩ := hM
  obtain ⟨hdc_2, h_prime_2⟩ := hD
  obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((cells.height_with_iff.jacobian_groupoid_props R).2 μ).2 Φ h.1.1).2.2.1 R' ρ
  have i1_heq_i2 := ((cells.height_with_iff.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations combined_geometry_hyp).2.2.2.2.2.1 R' ρ).2.2.2.2 D.tostep_function_structure_matrix_step_filtration_foundations μ Φ Φ' hdc_2
    h.1 diagonalize_cover_result hcomm
  refine ⟨Φ', ⟨i1_heq_i2, fun i j => ?_⟩, hcomm⟩
  show ρ (M.val i j) = gen_element_of_index_schanuel_main_existence (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
  rw [hcomm, (((pl R g D.tostep_function_structure_matrix_step_filtration_foundations hdc_2).2 (D.val i) (h_prime_2 i)).2.2.2.2.1 R' ρ).2, h.2 i j]

private lemma extended_curve_data.map_preserves_surjectivity (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M : extended_curve_data R g n} (hM : M.good_hypotheses)
    {R' : Type} [CommRing R'] (ρ : R →+* R') : (M.map ρ).good_hypotheses := by
  obtain ⟨hC, hp⟩ := hM
  exact ⟨((cells.height_with_iff.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations hC).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.tostep_function_structure_matrix_step_filtration_foundations hC).2 (M.val i) (hp i)).2.2.2.2.1 R' ρ).1⟩

private lemma step_function_structure_matrix_step_filtration_foundations.hahn_series_map_evaluation (C : step_function_structure_matrix_step_filtration_foundations R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).snd_via_image (ρ ∘ b) = (C.snd_via_image b).map ρ := by
  ext k
  simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map]

private lemma extended_curve_data.valid_transition.map (pl : embedding_structure_sieve_bilinear_intersection_axioms) (cells : pair_with_step_bound) {M D : extended_curve_data R g n} (hM : M.good_hypotheses)
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hs : M.valid_transition S b D) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (M.map ρ).valid_transition S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨corollary_Q, h_etale_chart_2, h_last_hyp_4, -⟩, hN, det_ratio_eq⟩, h_eval_sum_in_a, Φ, hiso, bilinear_form_neg_left⟩ := hs
  obtain ⟨Φ', i1_heq_i2, hcomm⟩ := extended_curve_data.matroid_isomorphism.map pl cells hM h_eval_sum_in_a hiso ρ
  rw [map_one] at i1_heq_i2
  have hD := (cells.height_with_iff.ring_span_char R g D.tostep_function_structure_matrix_step_filtration_foundations h_etale_chart_2).2.2.2.2.2.1 R' ρ
  have bilinear_form_neg_right : Φ' ((M.map ρ).tostep_function_structure_matrix_step_filtration_foundations.snd_via_image (ρ ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [show (M.map ρ).tostep_function_structure_matrix_step_filtration_foundations = M.tostep_function_structure_matrix_step_filtration_foundations.map ρ from rfl, step_function_structure_matrix_step_filtration_foundations.hahn_series_map_evaluation, hcomm, bilinear_form_neg_left]
    ext k
    simp [HahnSeries.map, HahnSeries.coeff_single]
  refine ⟨⟨⟨fun h hh => ?_, hD.1, h_last_hyp_4, Φ', i1_heq_i2.1, bilinear_form_neg_right⟩, hD.2.2.1 hN, ?_⟩,
    extended_curve_data.map_preserves_surjectivity pl cells h_eval_sum_in_a ρ, Φ', i1_heq_i2, bilinear_form_neg_right⟩
  · show ρ (b h) = 0
    rw [corollary_Q h hh, map_zero]
  · show IsUnit (D.tostep_function_structure_matrix_step_filtration_foundations.map ρ).derivative_product
    rw [hD.2.1]
    exact det_ratio_eq.map ρ

theorem main_theorem_hahn_series_coefficients_and_embeddings_4 : implication_a_b_to_e := by
  intro main_hypothesis_bundle_assembled pl R _ g n M hg hM
  have cells := main_hypothesis_bundle_assembled.cells
  refine ⟨extended_curve_data.alg_equiv_refl_identity pl cells hM, extended_curve_data.unique_threshold_index pl cells hM, fun _ _ _ => extended_curve_data.scale_constraints.unique_2,
    fun D μ Φ hD h => ⟨extended_curve_data.matroid_isomorphism.symm pl cells hM hD h, extended_curve_data.matroid_isomorphism.field_condition_implies pl cells hM hD h,
      extended_curve_data.matroid_isomorphism.bad_locus pl hM hD h, fun D' ν Ψ hD' h' => extended_curve_data.matroid_isomorphism.trans pl cells hD hD' h h'⟩,
    fun _ _ _ _ _ _ hM' hD' hs => extended_curve_data.valid_transition.loc_scale cells hM hM' hD' hs,
    fun hs _ _ _ hC => extended_curve_data.unique_extension pl cells hg hM hs hC,
    fun R' _ ρ => ⟨extended_curve_data.map_preserves_surjectivity pl cells hM ρ, fun _ _ _ hs => extended_curve_data.valid_transition.map pl cells hM hs ρ,
      fun D μ Φ hD h => (extended_curve_data.matroid_isomorphism.map pl cells hM hD h ρ).imp fun _ h => h.1⟩⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

import Proofs.hypothesis_implication_chain_2

open scoped LaurentSeries
open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open Cone

variable {g n : ℕ}

private lemma small_element_is_unit_in_char_zero (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (integral_covering_and_lifting.small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma small_nat_unit_of_val_one {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (integral_covering_and_lifting.small g : L) = 1) : IsUnit (integral_covering_and_lifting.small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma small_nat_unit_in_val_subring {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (integral_covering_and_lifting.small g : O) := by
  have kernel_nonzero : (integral_covering_and_lifting.small g : L) ≠ 0 := (small_element_is_unit_in_char_zero L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(integral_covering_and_lifting.small g : L)⁻¹, by simpa using h (integral_covering_and_lifting.small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [kernel_nonzero]

private lemma map_coefficients_commutes_with_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (C : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma graded_ring_ext {R : Type} [CommRing R] {C C' : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations R g} (hg : C.cardinality_delta_norm_bounds = C'.cardinality_delta_norm_bounds)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.c] using hc j (n + j)

private lemma chain_complex_injective_map_cancel {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'}
    (hρ : Function.Injective ρ) {C C' : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.cardinality_delta_norm_bounds = C'.cardinality_delta_norm_bounds := by simpa [integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.map] using congrArg integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds h
  exact graded_ring_ext hg fun j w => hρ (by rw [← map_coefficients_commutes_with_ring_hom, ← map_coefficients_commutes_with_ring_hom, h])

private lemma map_injective_hahn_series_coefficients_and_embeddings {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {M M' : extended_curve_data R g n} (h : M.map ρ = M'.map ρ) : M = M' := by
  have hc : M.tostep_function_structure_matrix_step_filtration_foundations = M'.tostep_function_structure_matrix_step_filtration_foundations := chain_complex_injective_map_cancel hρ (congrArg extended_curve_data.tostep_function_structure_matrix_step_filtration_foundations h)
  have frame_derivative_formula : M.val = M'.val := by
    funext i j
    exact hρ (congrFun (congrFun (congrArg extended_curve_data.val h) i) j)
  cases M
  cases M'
  simp only at hc frame_derivative_formula
  subst hc frame_derivative_formula
  rfl

private lemma map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] (M : extended_curve_data R g n) (ρ : R →+* R') (p : index_type_resolution_approximation_system n) :
    (M.map ρ).indicator_map p = ρ (M.indicator_map p) := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩ <;> rfl

private lemma alg_equiv_refl_identity (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {R : Type} [CommRing R] (C : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations R g) :
    C.matroid_isomorphism C 1 AlgEquiv.refl :=
  ⟨(cells.height_with_iff.jacobian_groupoid_props R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma chain_complex_equiv_transitive (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {R : Type} [CommRing R] {C D D' : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations R g}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.matroid_isomorphism D 1 Φ) (h' : C.matroid_isomorphism D' 1 Ψ) : D.matroid_isomorphism D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.height_with_iff.jacobian_groupoid_props R).2 1).2 Φ h.1
  have hc' := ((cells.height_with_iff.jacobian_groupoid_props R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma matrix_has_trivial_invariant {R : Type} [CommRing R] {M : extended_curve_data R g n} (h : M.degree_preservation_with_transcendental) :
    M.tostep_function_structure_matrix_step_filtration_foundations.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1 := fun L _ _ ρ =>
  ⟨fun _ => ((h L ρ).1 ⟨(), by simp⟩).1, fun _ => ⟨(), by simp⟩⟩

private lemma unit_small_modular_bound (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) (implication_a_b_to_e_2 : matrix_completeness_property) {L : Type} [Field L] [CharZero L]
    {M : extended_curve_data L g n} {S : Finset ℕ} (hg : 0 < g) (hM : M.period_matrix_structure S) : M.valid_transition S 0 M := by
  obtain ⟨⟨hV, hE, hN, hS⟩, h_diag_result⟩ := hM
  have bilinear_form_neg_left : M.snd_via_image (0 : Fin (2 * g) → L) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.snd_via_image, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  refine ⟨⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, alg_equiv_refl_identity cells M.tostep_function_structure_matrix_step_filtration_foundations, bilinear_form_neg_left⟩, hN,
    (cells.normalForm L g M.tostep_function_structure_matrix_step_filtration_foundations hg (small_element_is_unit_in_char_zero L g) hV hE).1⟩, h_diag_result, AlgEquiv.refl,
    (implication_a_b_to_e_2 L g n M hg h_diag_result).1, bilinear_form_neg_left⟩

private lemma derivation_not_something (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) (scale_power_two : integral_covering_and_lifting.coherent_pair_property) {L : Type} [Field L]
    {D : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations L g} (hg : 0 < g) (hD : D.good_hypotheses) (hδ : D.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) : ¬ D.axiomatic_witness_structure := fun hb =>
  (scale_power_two L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.integrally_closed_curve L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma existence_of_large_coefficient (maximal : integral_covering_and_lifting.discriminant_isomorphism_transfer) (scale_power_two : integral_covering_and_lifting.coherent_pair_property) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (integral_covering_and_lifting.small g : O)) {D₀ : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations O g}
    {D' : integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations L g} {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.good_hypotheses) (hδ : D₀.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1)
    (hV : D'.good_hypotheses) (hN : D'.sub_equiv_mapped_inductive) (hiso : (D₀.map O.subtype).matroid_isomorphism D' 1 Φ) :
    ∃ q ∈ integral_covering_and_lifting.tail_index_range g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (scale_power_two O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma unit_scaling_preserves_property_hahn_series_coefficients_and_embeddings (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {R : Type} [CommRing R] {M M' : extended_curve_data R g n} {μ : Rˣ}
    (hV : M.tostep_function_structure_matrix_step_filtration_foundations.good_hypotheses) (hN : M.sub_equiv_mapped_inductive) (h : M.scale_constraints μ M') : M'.sub_equiv_mapped_inductive := by
  obtain ⟨C', -, -, eval2_homogeneous_scaling_compatible_embedding_lifting, -, -, -, hN', -⟩ := (cells.height_with_iff.ring_span_char R g M.tostep_function_structure_matrix_step_filtration_foundations hV).2.2.2.2.1 μ
  have hC : M'.tostep_function_structure_matrix_step_filtration_foundations = C' := graded_ring_ext (h.1.trans eval2_homogeneous_scaling_compatible_embedding_lifting.1.symm) fun j w => by
    have hj := h.2 (Sum.inl (j, w))
    simp only [extended_curve_data.indicator_map, Sum.elim_inl, index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions] at hj
    rw [hj, eval2_homogeneous_scaling_compatible_embedding_lifting.2]
  have hC' : C'.sub_equiv_mapped_inductive := hN' hN
  rw [← hC] at hC'
  exact hC'

private lemma prime_absolute_value_bound {p : index_type_resolution_approximation_system n} (hp : p ∈ full_index_range g n) : p.masked_perturbed_ratio_flat_main_constructions.natAbs ≤ (4 * g + 2) ^ 4 := by
  have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [full_index_range, Finset.inl_mem_disjSum] at hp
    simp only [integral_covering_and_lifting.full_index_range, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h3] at hp
    simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl]
    generalize (4 * g + 2) ^ 2 = M at h1 h2 hp
    omega
  · rw [full_index_range, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inr, Int.natAbs_natCast]
    omega

private lemma sqrt_coeff_positive (hg : 0 < g) {p : index_type_resolution_approximation_system n} (hp : p ∈ tail_index_range g n) : 0 < p.masked_perturbed_ratio_flat_main_constructions := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [tail_index_range, Finset.inl_mem_disjSum] at hp
    simp only [integral_covering_and_lifting.tail_index_range, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl]
    omega
  · rw [tail_index_range, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inr]
    omega

private lemma system_covers_pair {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → index_type_resolution_approximation_system n} {cell : Fin Q.r → Finset ℕ}
    (hQ : system_compatibility g n S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ integral_covering_and_lifting.tail_index_range g) : ∃ p ∈ Q.affine_ratio_map, co p = Sum.inl q := by
  have hq' : (Sum.inl q : index_type_resolution_approximation_system n) ∈ full_index_range g n := by
    rw [full_index_range, Finset.inl_mem_disjSum]
    simp only [integral_covering_and_lifting.tail_index_range, integral_covering_and_lifting.full_index_range, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  have hr : (Sum.inl q : index_type_resolution_approximation_system n) ∈ Set.range co := by
    rw [hQ.box.1]
    exact hq'
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, (hQ.box.2.2 p).2 ?_, hp⟩
  rw [hp, tail_index_range, Finset.inl_mem_disjSum]
  exact hq

theorem main_implication_a_e_n_to_o : implication_main_hypotheses_to_main_system_conjunction := by
  intro main_hypothesis_bundle_assembled implication_a_b_to_e_2 table g n S₀ Q co cell hg hQ
  have cells := main_hypothesis_bundle_assembled.cells
  have hwt : ∀ p, Q.wt p = (co p).masked_perturbed_ratio_flat_main_constructions := hQ.box.2.1
  have hcell : ∀ p, co p ∈ full_index_range g n := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.degree_constraints.1]
      exact Nat.factorial_pos _
    · rw [hwt] at hp ⊢
      rw [hQ.degree_constraints.1, integral_covering_and_lifting.small, ← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) (prime_absolute_value_bound (hcell p)))
    · rw [hwt]
      exact sqrt_coeff_positive hg ((hQ.box.2.2 p).1 hp)
  · intro L _ _ x hx
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    have cone_satisfaction : M.degree_preservation_with_transcendental := ((table g n S₀ Q co cell hg hQ L).1 M hM).1.1 hx
    have h_closed_bound := implication_a_b_to_e_2 L g n M hg hM.2
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.triple_from_pair L M hM (Q.base, M.indicator_map ∘ co)).2 ⟨0, M, ?_, rfl⟩
      rw [hQ.cells.1]
      exact unit_small_modular_bound cells implication_a_b_to_e_2 hg hM
    · rw [hwt] at hp ⊢
      simp only [Function.comp_apply]
      rcases co_intertwining : co p with ⟨j, w⟩ | ⟨i, k⟩
      · rw [co_intertwining] at hp
        simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl, extended_curve_data.indicator_map] at hp ⊢
        rcases hp.lt_or_eq with h | h
        · exact Or.inl (hM.1.2.1 _ _ h)
        · by_cases hj : j ∈ M.cardinality_delta_norm_bounds
          · left
            simp [integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.c, hM.1.1.zero _ hj]
          · right
            refine ⟨h, ?_⟩
            rw [integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.c, h, zero_sub]
            simpa using hM.1.1.valuation_subring_span_decomposition _ hj _ hj
      · have hk := hcell p
        rw [co_intertwining, full_index_range, Finset.inr_mem_disjSum] at hk
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hk
        rw [co_intertwining] at hp
        simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inr] at hp
        omega
    · obtain ⟨b, D, hD, hz⟩ := (hQ.triple_from_pair L M hM z).1 hz
      obtain ⟨Φ, hΦ, -⟩ := hD.2.2
      have h_ideal_restrict_eq : D.good_hypotheses := hD.2.1
      have h_dist_bound_4 : D.tostep_function_structure_matrix_step_filtration_foundations.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1 :=
        matrix_has_trivial_invariant ((h_closed_bound.2.2.2.1 D 1 Φ h_ideal_restrict_eq hΦ).2.1 cone_satisfaction)
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      refine derivation_not_something cells main_hypothesis_bundle_assembled.scale hg h_ideal_restrict_eq.1 h_dist_bound_4
        ((cells.integrally_closed_curve L g D.tostep_function_structure_matrix_step_filtration_foundations hg h_ideal_restrict_eq.1).2.1 (small_element_is_unit_in_char_zero L g).ne_zero hD.1.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, hcop⟩ := system_covers_pair hQ hq
      have h0 := kernel_nonzero p hp
      rw [← hz] at h0
      simpa [extended_curve_data.indicator_map, hcop] using h0
    · obtain ⟨M', Φ, good_hypotheses_12, eval2_homogeneous_scaling_compatible_embedding_lifting, hiso, group_convolution_form⟩ := h_closed_bound.2.1 (Units.mk0 μ hμ)
      have co_intertwining : M'.indicator_map ∘ co = Q.loc_scale μ (M.indicator_map ∘ co) := by
        funext p
        simp only [Function.comp_apply, System.loc_scale, eval2_homogeneous_scaling_compatible_embedding_lifting.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have modular_form : M'.period_matrix_structure S₀ := group_convolution_form S₀ hM
      have degree_preservation : M'.degree_preservation_with_transcendental := (h_closed_bound.2.2.2.1 M' _ Φ good_hypotheses_12 hiso).2.1 cone_satisfaction
      refine ⟨co_intertwining ▸ ((table g n S₀ Q co cell hg hQ L).1 M' modular_form).1.2 degree_preservation, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.triple_from_pair L M hM z).1 hz
      obtain ⟨D', -, -, h_divisibility_7, -⟩ := (implication_a_b_to_e_2 L g n D hg hD.2.1).2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := h_closed_bound.2.2.2.2.1 _ M' D D' (cell z.1) b eval2_homogeneous_scaling_compatible_embedding_lifting h_divisibility_7 hD
      rw [← co_intertwining]
      refine (hQ.triple_from_pair L M' modular_form _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [Function.comp_apply, System.loc_scale, h_divisibility_7.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v frame_derivative_formula
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    exact hQ.pullback_uniqueness L M S b hM hS v frame_derivative_formula
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.triple_from_pair L M hM z).1 hz
    rw [hQ.degree_constraints.1] at hW
    have hs : IsUnit (integral_covering_and_lifting.small g : O) := small_nat_unit_of_val_one hW
    have closed_under_d : ∀ p, D.indicator_map (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    have h_log_height_4 := table g n S₀ Q co cell hg hQ L
    obtain ⟨D₀, h₀, is_unit_preserved_under_ring_map, hiff⟩ := h_log_height_4.2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 closed_under_d
    have hδ₀ : D₀.degree_preservation_with_transcendental := hiff.1 (by rw [hz2]; exact hl)
    have h_map_tow : D₀.tostep_function_structure_matrix_step_filtration_foundations.map O.subtype = D.tostep_function_structure_matrix_step_filtration_foundations := congrArg extended_curve_data.tostep_function_structure_matrix_step_filtration_foundations is_unit_preserved_under_ring_map
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := existence_of_large_coefficient main_hypothesis_bundle_assembled.maximal main_hypothesis_bundle_assembled.scale hg hs h₀.1 (matrix_has_trivial_invariant hδ₀)
        hD.2.1.1 hD.1.2.1 (by rw [h_map_tow]; exact alg_equiv_refl_identity cells D.tostep_function_structure_matrix_step_filtration_foundations)
      obtain ⟨p, hp, hcop⟩ := system_covers_pair hQ hq
      refine ⟨p, hp, ?_⟩
      have hmem : D.c q.1 q.2 ∈ O := by simpa [extended_curve_data.indicator_map, hcop] using closed_under_d p
      rw [← hz2]
      simp only [Function.comp_apply, hcop, extended_curve_data.indicator_map, Sum.elim_inl]
      exact le_antisymm ((O.valuation_le_one_iff _).2 hmem) (not_lt.1 hnot)
    · have h_cc_nonzero : η ≠ 0 := by
        rintro rfl
        simp at hη
      have h_eta_cond : η ∈ O := (O.valuation_le_one_iff _).1 hη.le
      obtain ⟨u, hu⟩ := (O.valuation_eq_one_iff ⟨η, h_eta_cond⟩).2 hη
      have house_pow_le_pow_house : ∀ w : ℤ, O.subtype ↑(u ^ w) = η ^ w := fun w => by
        have h : ((Units.map (O.subtype : O →* L) (u ^ w) : Lˣ) : L) = η ^ w := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, hu]
          rfl
        exact h
      have sieve_bound_apply := implication_a_b_to_e_2 L g n D hg hD.2.1
      obtain ⟨D', -, ideal_sheaf_restrict_eq_2, h_divisibility_7, -⟩ := sieve_bound_apply.2.1 (Units.mk0 η h_cc_nonzero)
      obtain ⟨E, Ψ, h_proper_analytic_6, h_exists_prop, exists_orthogonal_decomp, -⟩ := (implication_a_b_to_e_2 O g n D₀ hg h₀).2.1 u
      have h_degree_preservation_2 : E.degree_preservation_with_transcendental := ((implication_a_b_to_e_2 O g n D₀ hg h₀).2.2.2.1 E u Ψ h_proper_analytic_6 exists_orthogonal_decomp).2.1 hδ₀
      have hc : D'.indicator_map ∘ co = Q.loc_scale η z.2 := by
        rw [← hz2]
        funext p
        simp only [Function.comp_apply, System.loc_scale, h_divisibility_7.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have indicator_in_o : ∀ p, D'.indicator_map (co p) ∈ O := fun p => by
        have h : (D'.indicator_map ∘ co) p ∈ O := by
          rw [hc]
          refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
          rw [map_zpow₀, hη, one_zpow]
        exact h
      obtain ⟨E', -, h_mapped_sub_exists, h_matrix_product_2⟩ := h_log_height_4.2.2 O D' z.1 hs ideal_sheaf_restrict_eq_2 (unit_scaling_preserves_property_hahn_series_coefficients_and_embeddings cells hD.2.1.1 hD.1.2.1 h_divisibility_7)
        (h_divisibility_7.1.trans hD.1.1.2.2.1) indicator_in_o
      have h_field_range : E.map O.subtype = D' := by
        refine sieve_bound_apply.2.2.1 (Units.mk0 η h_cc_nonzero) _ _ ⟨?_, fun p => ?_⟩ h_divisibility_7
        · rw [← is_unit_preserved_under_ring_map]
          exact h_exists_prop.1
        · rw [← is_unit_preserved_under_ring_map, map_coeff_composition, map_coeff_composition, h_exists_prop.2, map_mul, house_pow_le_pow_house, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_idempotent : E' = E := map_injective_hahn_series_coefficients_and_embeddings (ρ := O.subtype) Subtype.val_injective (h_mapped_sub_exists.trans h_field_range.symm)
      rw [h_idempotent] at h_matrix_product_2
      rw [← hc]
      exact h_matrix_product_2.2 h_degree_preservation_2
  · rintro L _ _ x O hx poly_unit_derivative ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.triple_from_pair L M hM z).1 hz
    obtain ⟨b', D', hD', log_house_bound_4⟩ := (hQ.triple_from_pair L M hM z').1 hz'
    have hs : IsUnit (integral_covering_and_lifting.small g : O) := small_nat_unit_in_val_subring poly_unit_derivative
    have closed_under_d : ∀ p, D.indicator_map (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    obtain ⟨D₀, h₀, is_unit_preserved_under_ring_map, hiff⟩ :=
      (table g n S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 closed_under_d
    have hδ₀ : D₀.degree_preservation_with_transcendental := hiff.1 (by rw [hz2]; exact hl)
    have h_map_tow : D₀.tostep_function_structure_matrix_step_filtration_foundations.map O.subtype = D.tostep_function_structure_matrix_step_filtration_foundations := congrArg extended_curve_data.tostep_function_structure_matrix_step_filtration_foundations is_unit_preserved_under_ring_map
    obtain ⟨Φ, hΦ, -⟩ := hD.1.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := existence_of_large_coefficient main_hypothesis_bundle_assembled.maximal main_hypothesis_bundle_assembled.scale hg hs h₀.1 (matrix_has_trivial_invariant hδ₀)
      hD'.2.1.1 hD'.1.2.1 (by rw [h_map_tow]; exact chain_complex_equiv_transitive cells hΦ hΨ)
    obtain ⟨p, hp, hcop⟩ := system_covers_pair hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← log_house_bound_4]
    simpa [extended_curve_data.indicator_map, hcop] using not_lt.1 hnot

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

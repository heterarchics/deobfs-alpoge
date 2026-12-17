import Proofs.adic_valuation_chain

open scoped LaurentSeries
open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
open coefficient_bundle Cone

variable {g : ℕ}

private lemma small_element_is_unit_in_char_zero (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma small_nat_unit_of_val_one {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (small g : L) = 1) : IsUnit (small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma small_nat_unit_in_val_subring {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (small g : O) := by
  have kernel_nonzero : (small g : L) ≠ 0 := (small_element_is_unit_in_char_zero L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : L)⁻¹, by simpa using h (small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [kernel_nonzero]

private lemma map_coefficients_commutes_with_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma graded_ring_ext {R : Type} [CommRing R] {C C' : step_function_structure_matrix_step_filtration_foundations R g} (hg : C.cardinality_delta_norm_bounds = C'.cardinality_delta_norm_bounds)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [step_function_structure_matrix_step_filtration_foundations.c] using hc j (n + j)

private lemma map_injective_hahn_series_coefficients_and_embeddings {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C C' : step_function_structure_matrix_step_filtration_foundations R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.cardinality_delta_norm_bounds = C'.cardinality_delta_norm_bounds := by simpa [step_function_structure_matrix_step_filtration_foundations.map] using congrArg step_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds h
  exact graded_ring_ext hg fun j w => hρ (by rw [← map_coefficients_commutes_with_ring_hom, ← map_coefficients_commutes_with_ring_hom, h])

private lemma alg_equiv_refl_identity (cells : pair_with_step_bound) {R : Type} [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g) : C.matroid_isomorphism C 1 AlgEquiv.refl :=
  ⟨(cells.height_with_iff.jacobian_groupoid_props R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma unit_small_modular_bound (cells : pair_with_step_bound) {L : Type} [Field L] [CharZero L] {C : step_function_structure_matrix_step_filtration_foundations L g} {S : Finset ℕ}
    (hg : 0 < g) (hC : C.period_matrix_structure S) : C.valid_transition S 0 C := by
  obtain ⟨hV, hE, hN, hS⟩ := hC
  refine ⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, alg_equiv_refl_identity cells C, ?_⟩, hN, ?_⟩
  · simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  · exact (cells.normalForm L g C hg (small_element_is_unit_in_char_zero L g) hV hE).1

private lemma chain_complex_equiv_transitive (cells : pair_with_step_bound) {R : Type} [CommRing R] {C D D' : step_function_structure_matrix_step_filtration_foundations R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.matroid_isomorphism D 1 Φ) (h' : C.matroid_isomorphism D' 1 Ψ) : D.matroid_isomorphism D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.height_with_iff.jacobian_groupoid_props R).2 1).2 Φ h.1
  have hc' := ((cells.height_with_iff.jacobian_groupoid_props R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma derivation_not_something (cells : pair_with_step_bound) (scale_power_two : coherent_pair_property) {L : Type} [Field L] {D : step_function_structure_matrix_step_filtration_foundations L g} (hg : 0 < g)
    (hD : D.good_hypotheses) (hδ : D.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) : ¬ D.axiomatic_witness_structure := fun hb =>
  (scale_power_two L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.integrally_closed_curve L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma existence_of_large_coefficient (maximal : discriminant_isomorphism_transfer) (scale_power_two : coherent_pair_property) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (small g : O)) {D₀ : step_function_structure_matrix_step_filtration_foundations O g} {D' : step_function_structure_matrix_step_filtration_foundations L g}
    {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.good_hypotheses) (hδ : D₀.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) (hV : D'.good_hypotheses) (hN : D'.sub_equiv_mapped_inductive)
    (hiso : (D₀.map O.subtype).matroid_isomorphism D' 1 Φ) : ∃ q ∈ tail_index_range g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (scale_power_two O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma system_covers_pair {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : system_compatibility g S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ tail_index_range g) : ∃ p ∈ Q.affine_ratio_map, co p = q := by
  have hq' : q ∈ (full_index_range g : Set (ℕ × ℤ)) := by
    simp only [tail_index_range, full_index_range, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  obtain ⟨p, hp⟩ := hQ.box.1 ▸ hq'
  exact ⟨p, (hQ.box.2.2 p).2 (hp ▸ hq), hp⟩

private lemma exists_containment_element {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : system_compatibility g S₀ Q co cell) {L : Type} [Field L] [CharZero L] {x : Fin Q.N → L} (hx : Q.is_cone_point x) :
    ∃ C : step_function_structure_matrix_step_filtration_foundations L g, C.period_matrix_structure S₀ ∧ C.pad_with_one co = x :=
  (hQ.point L x).1 hx.1

theorem main_result_276 : chain_implies_main_system_definition := by
  intro cells maximal scale_power_two theorem_power_of_two_bounds g S₀ Q co cell hg hQ
  have hwt : ∀ p, Q.wt p = (co p).2 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ full_index_range g := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.degree_constraints.1]
      exact Nat.factorial_pos _
    · have hb := hcell p
      simp only [full_index_range, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb
      have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h3] at hb
      rw [hwt] at hp ⊢
      rw [hQ.degree_constraints.1, small, ← Int.natAbs_dvd]
      refine Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) ?_)
      generalize (4 * g + 2) ^ 2 = M at h1 h2 hb
      omega
    · rw [hwt]
      have h := (hQ.box.2.2 p).1 hp
      simp only [tail_index_range, Finset.mem_product, Finset.mem_Icc] at h
      omega
  · intro L _ _ x hx
    obtain ⟨C, hC, rfl⟩ := exists_containment_element hQ hx
    have h_closure_bound : C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1 := ((theorem_power_of_two_bounds g S₀ Q co cell hg hQ L).1 C hC).1.1 hx
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.triple_from_pair L C hC (Q.base, C.pad_with_one co)).2 ⟨0, C, ?_, rfl⟩
      rw [hQ.cells.1]
      exact unit_small_modular_bound cells hg hC
    · rw [hwt] at hp
      rw [hwt]
      simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one]
      rcases hp.lt_or_eq with h | h
      · exact Or.inl (hC.2.1 _ _ h)
      · by_cases hj : (co p).1 ∈ C.cardinality_delta_norm_bounds
        · left
          simp [step_function_structure_matrix_step_filtration_foundations.c, hC.1.zero _ hj]
        · right
          refine ⟨h, ?_⟩
          rw [step_function_structure_matrix_step_filtration_foundations.c, h, zero_sub]
          simpa using hC.1.valuation_subring_span_decomposition _ hj _ hj
    · obtain ⟨b, D, hD, hz⟩ := (hQ.triple_from_pair L C hC z).1 hz
      have h_ideal_restrict_eq := hD.1.2.1
      obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
      have h_dist_bound_4 := (scale_power_two L g C D hg hC.1).2.1 1 Φ h_ideal_restrict_eq hΦ h_closure_bound
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      refine derivation_not_something cells scale_power_two hg h_ideal_restrict_eq h_dist_bound_4 ((cells.integrally_closed_curve L g D hg h_ideal_restrict_eq).2.1 (small_element_is_unit_in_char_zero L g).ne_zero hD.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := system_covers_pair hQ hq
      rw [← hz] at kernel_nonzero
      exact kernel_nonzero p hp
    · obtain ⟨C', Φ, eval_homogeneous, eval2_homogeneous_scaling_compatible_embedding_lifting, hiso, -, -, hN, hE⟩ :=
        (cells.height_with_iff.ring_span_char L g C hC.1).2.2.2.2.1 (Units.mk0 μ hμ)
      have co_intertwining : C'.pad_with_one co = Q.loc_scale μ (C.pad_with_one co) := by
        funext p
        simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one, System.loc_scale, eval2_homogeneous_scaling_compatible_embedding_lifting.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_modular_form_struct : C'.period_matrix_structure S₀ := ⟨eval_homogeneous, hE hC.2.1, hN hC.2.2.1, eval2_homogeneous_scaling_compatible_embedding_lifting.1.trans hC.2.2.2⟩
      have homogeneity_degree := (scale_power_two L g C C' hg hC.1).2.1 _ Φ eval_homogeneous hiso h_closure_bound
      refine ⟨co_intertwining ▸ ((theorem_power_of_two_bounds g S₀ Q co cell hg hQ L).1 C' h_modular_form_struct).1.2 homogeneity_degree, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.triple_from_pair L C hC z).1 hz
      obtain ⟨D', Ψ, ideal_sheaf_restrict_eq_2, h_divisibility_7, -⟩ := (cells.height_with_iff.ring_span_char L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := (scale_power_two L g C D hg hC.1).1 _ C' D' _ b eval2_homogeneous_scaling_compatible_embedding_lifting h_divisibility_7 hD
      rw [← co_intertwining]
      refine (hQ.triple_from_pair L C' h_modular_form_struct _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one, System.loc_scale, h_divisibility_7.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v frame_derivative_formula
    obtain ⟨C, hC, rfl⟩ := exists_containment_element hQ hx
    exact hQ.pullback_uniqueness L C S b hC hS v frame_derivative_formula
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨C, hC, rfl⟩ := exists_containment_element hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.triple_from_pair L C hC z).1 hz
    rw [hQ.degree_constraints.1] at hW
    have hs : IsUnit (small g : O) := small_nat_unit_of_val_one hW
    have closed_under_d : ∀ p, D.pad_with_one co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, is_unit_preserved_under_ring_map, hiff⟩ :=
      (theorem_power_of_two_bounds g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 closed_under_d
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := existence_of_large_coefficient maximal scale_power_two hg hs h₀ hδ₀ hD.1.2.1 hD.2.1
        (by rw [is_unit_preserved_under_ring_map]; exact alg_equiv_refl_identity cells D)
      obtain ⟨p, hp, rfl⟩ := system_covers_pair hQ hq
      refine ⟨p, hp, ?_⟩
      rw [← hz2]
      exact le_antisymm ((O.valuation_le_one_iff _).2 (closed_under_d p)) (not_lt.1 hnot)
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
      obtain ⟨D', -, ideal_sheaf_restrict_eq_2, h_divisibility_7, -, -, -, hN', -⟩ :=
        (cells.height_with_iff.ring_span_char L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 η h_cc_nonzero)
      obtain ⟨E, Ψ, h_proper_analytic_6, h_exists_prop, exists_orthogonal_decomp, -⟩ := (cells.height_with_iff.ring_span_char O g D₀ h₀).2.2.2.2.1 u
      have h_degree_preservation_2 := (scale_power_two O g D₀ E hg h₀).2.1 u Ψ h_proper_analytic_6 exists_orthogonal_decomp hδ₀
      have hc : D'.pad_with_one co = Q.loc_scale η z.2 := by
        rw [← hz2]
        funext p
        simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one, System.loc_scale, h_divisibility_7.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have indicator_in_o : ∀ p, D'.pad_with_one co p ∈ O := fun p => by
        rw [hc]
        refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
        rw [map_zpow₀, hη, one_zpow]
      obtain ⟨E', -, h_mapped_sub_exists, h_matrix_product_2⟩ :=
        (theorem_power_of_two_bounds g S₀ Q co cell hg hQ L).2.2 O D' z.1 hs ideal_sheaf_restrict_eq_2 (hN' hD.2.1) (h_divisibility_7.1.trans hD.1.2.2.1) indicator_in_o
      have h_field_range : E.map O.subtype = D' := by
        refine graded_ring_ext ?_ fun j w => ?_
        · rw [h_divisibility_7.1, ← is_unit_preserved_under_ring_map]
          exact h_exists_prop.1
        · rw [map_coefficients_commutes_with_ring_hom, h_exists_prop.2, map_mul, house_pow_le_pow_house, ← map_coefficients_commutes_with_ring_hom, is_unit_preserved_under_ring_map, h_divisibility_7.2, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_idempotent : E' = E := map_injective_hahn_series_coefficients_and_embeddings (ρ := O.subtype) Subtype.val_injective (h_mapped_sub_exists.trans h_field_range.symm)
      rw [h_idempotent] at h_matrix_product_2
      rw [← hc]
      exact h_matrix_product_2.2 h_degree_preservation_2
  · rintro L _ _ x O hx poly_unit_derivative ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨C, hC, rfl⟩ := exists_containment_element hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.triple_from_pair L C hC z).1 hz
    obtain ⟨b', D', hD', log_house_bound_4⟩ := (hQ.triple_from_pair L C hC z').1 hz'
    have hs : IsUnit (small g : O) := small_nat_unit_in_val_subring poly_unit_derivative
    have closed_under_d : ∀ p, D.pad_with_one co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, is_unit_preserved_under_ring_map, hiff⟩ :=
      (theorem_power_of_two_bounds g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 closed_under_d
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := existence_of_large_coefficient maximal scale_power_two hg hs h₀ hδ₀ hD'.1.2.1 hD'.2.1
      (by rw [is_unit_preserved_under_ring_map]; exact chain_complex_equiv_transitive cells hΦ hΨ)
    obtain ⟨p, hp, rfl⟩ := system_covers_pair hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← log_house_bound_4]
    exact not_lt.1 hnot

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure

import Proofs.adic_valuation_chain
import Proofs.hahn_series_coefficients_5

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure

open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting coefficient_bundle

variable {g : ℕ}

private theorem curve_map_commutes_with_evaluation {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : step_function_structure_matrix_step_filtration_foundations R g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).pad_with_one co = ρ ∘ C.pad_with_one co :=
  rfl

private theorem map_map_composition_hahn_series_coefficients_and_embeddings {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (σ : R' →+* R'') (C : step_function_structure_matrix_step_filtration_foundations R g) : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show step_function_structure_matrix_step_filtration_foundations.mk _ _ = step_function_structure_matrix_step_filtration_foundations.mk _ _
  congr 1

private theorem map_injective_hahn_series_coefficients_and_embeddings {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C D : step_function_structure_matrix_step_filtration_foundations R g} (h : C.map ρ = D.map ρ) : C = D := by
  obtain ⟨linear_recurrence_and_polynomial_bounds, const_in_poly_filtration⟩ := C
  obtain ⟨theta_automorphic_forms, weighted_derivative_combination⟩ := D
  have hS : linear_recurrence_and_polynomial_bounds = theta_automorphic_forms := congrArg step_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds h
  have hf : const_in_poly_filtration = weighted_derivative_combination := by
    funext j
    ext n
    exact hρ (congrArg (fun E : step_function_structure_matrix_step_filtration_foundations R' g => (E.f j).coeff n) h)
  rw [hS, hf]

private theorem aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem range_cover_propagation {N : ℕ} {co : Fin N → ℕ × ℤ} (h : Set.range co = full_index_range g)
    {P : ℕ × ℤ → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ full_index_range g, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem nonvanishing_alg_closed_char {R : Type} [CommRing R] {C : step_function_structure_matrix_step_filtration_foundations R g} {ι : Type} {δ : ι → R}
    (h : C.discriminant_divisibility_discriminant_fiber_algebra δ) : (C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem nonvanishing_field_char {L : Type} [Field L] {C : step_function_structure_matrix_step_filtration_foundations L g} {ι : Type} {δ : ι → L}
    (h : C.discriminant_divisibility_discriminant_fiber_algebra δ) : (C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [nonvanishing_alg_closed_char h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem nonvanishing_local_ring_char {O : Type} [CommRing O] [IsLocalRing O] {C : step_function_structure_matrix_step_filtration_foundations O g} {ι : Type}
    {δ : ι → O} (h : C.discriminant_divisibility_discriminant_fiber_algebra δ) : (C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
  rw [nonvanishing_alg_closed_char h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure (ResidueField O))
      ((algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp (residue O))
    refine ⟨l, ?_⟩
    by_contra hu
    apply hl
    rw [RingHom.comp_apply, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu), map_zero]
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (hl.map ρ).ne_zero⟩

private theorem map_preserves_reduction (cells : pair_with_step_bound) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (hg : 0 < g)
    {C : step_function_structure_matrix_step_filtration_foundations R g} (hs : IsUnit (small g : R)) (hC : C.good_hypotheses) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : step_function_structure_matrix_step_filtration_foundations R g} (h : C.valid_transition S b D) : (C.map ρ).valid_transition S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, is_unit_preserved_under_ring_map, -⟩ := cells.height_with_iff.ring_span_char R g D hst.2.1
  refine ⟨((cells.unique_lift_x R g C hg hs hC).1 S b D hst).2.2 R' ρ, (is_unit_preserved_under_ring_map R' ρ).2.2.1 hN, ?_⟩
  rw [(is_unit_preserved_under_ring_map R' ρ).2.1]
  exact hj.map ρ

private theorem relation_targets_finite (cells : pair_with_step_bound) {L : Type} [Field L] (hg : 0 < g) (hs : IsUnit (small g : L))
    {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.good_hypotheses) : {D : step_function_structure_matrix_step_filtration_foundations L g | ∃ S b, C.valid_transition S b D}.Finite := by
  obtain ⟨T, hT⟩ := cells.finite_covering_descent_2 L (AlgebraicClosure L) g C hg hs hC
  obtain ⟨r, C', group_action_jet_smoothness⟩ := hT ⊤ fun x _ => Algebra.mem_top
  let σ : (⊤ : Subalgebra L (AlgebraicClosure L)) →+* AlgebraicClosure L :=
    (⊤ : Subalgebra L (AlgebraicClosure L)).val.toRingHom
  refine Set.Finite.of_finite_image ((Set.finite_range fun a => (C' a).map σ).subset ?_)
    fun D _ D' _ h => map_injective_hahn_series_coefficients_and_embeddings (algebraMap L (AlgebraicClosure L)).injective h
  rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
  have h := map_preserves_reduction cells (algebraMap L (AlgebraicClosure L)) hg hs hC hD
  have e : C.map (algebraMap L (AlgebraicClosure L)) =
      (C.map (algebraMap L (⊤ : Subalgebra L (AlgebraicClosure L)))).map σ := by
    rw [map_map_composition_hahn_series_coefficients_and_embeddings]
    rfl
  rw [e] at h
  obtain ⟨a, ha⟩ := group_action_jet_smoothness.2 (AlgebraicClosure L) σ S _ _ h
  exact ⟨a, ha.symm⟩

private theorem relation_lifts_along_ring_hom_adic_valuation_main_theorems (cells : pair_with_step_bound) {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : system_compatibility g S₀ Q co cell) {L : Type} [Field L] [CharZero L]
    {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.period_matrix_structure S₀) (homogeneous_submodule_as_span : Q.bounded_orbit_point (C.pad_with_one co)) {L' : Type} [Field L'] (ρ : L →+* L')
    {S : Finset ℕ} {b : Fin (2 * g) → L'} {D : step_function_structure_matrix_step_filtration_foundations L' g} (h : (C.map ρ).valid_transition S b D) :
    ∃ D' : step_function_structure_matrix_step_filtration_foundations L g, (∃ S' b', C.valid_transition S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, h_rewrite_3, -⟩ := cells.height_with_iff.ring_span_char L g C hC.1
  have h_kernel_bound_4 : (C.map ρ).period_matrix_structure S₀ :=
    ⟨(h_rewrite_3 L' ρ).1, fun j w hw => by show ρ (C.c j w) = 0; rw [hC.2.1 j w hw, map_zero],
      (h_rewrite_3 L' ρ).2.2.1 hC.2.2.1, hC.2.2.2⟩
  have h_etale_chart_2 : D.good_hypotheses := h.1.2.1
  have h_valuation_bound_4 : D.cardinality_delta_norm_bounds = S := h.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨h_valuation_bound_4 ▸ h_etale_chart_2.card, fun i hi => h_etale_chart_2.range i (h_valuation_bound_4 ▸ hi)⟩
  have hz : (S', D.pad_with_one co) ∈ Q.triple_from_pair ((C.map ρ).pad_with_one co) :=
    (hD.triple_from_pair L' (C.map ρ) h_kernel_bound_4 (S', D.pad_with_one co)).2 ⟨b, D, by rw [hS']; exact h, rfl⟩
  rw [curve_map_commutes_with_evaluation] at hz
  obtain ⟨z', hz', z_decomposition⟩ := homogeneous_submodule_as_span L' ρ _ hz
  obtain ⟨b', D', h_solution_exists, co_intertwining⟩ := (hD.triple_from_pair L C hC z').1 hz'
  refine ⟨D', ⟨_, b', h_solution_exists⟩, ?_⟩
  obtain ⟨-, -, -, -, -, h_map_rho_eq, -⟩ := cells.height_with_iff.ring_span_char L g D' h_solution_exists.1.2.1
  have h1 : S' = z'.1 := congrArg Prod.fst z_decomposition
  have h2 : D.pad_with_one co = ρ ∘ z'.2 := congrArg Prod.snd z_decomposition
  refine hahn_series_coefficient_identities.curve_extensionality_hahn_series_coefficient_identities cells.height_with_iff.ring_span_char cells.height_with_iff.relation hg h_etale_chart_2 (h_map_rho_eq L' ρ).1 h.2.1 ((h_map_rho_eq L' ρ).2.2.1 h_solution_exists.2.1) ?_ ?_
  · rw [h_valuation_bound_4, ← hS', h1]
    exact h_solution_exists.1.2.2.1.symm
  · refine range_cover_propagation hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← co_intertwining] at this
    exact this

theorem prop_a_implies_c : final_conclusion_power_of_two_bounds := by
  intro cells g S₀ Q co cell hg hD L _ _
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.height_with_iff.ring_span_char
  refine ⟨fun C hC => ⟨?_, ?_, ?_⟩, fun C C' hC hC' hN hN' hr_intro co_intertwining => ?_,
    fun O D S h_remainder_11 h_etale_chart_2 hDN hr_intro co_intertwining => ?_⟩
  · have hx := (hD.point L (C.pad_with_one co)).2 ⟨C, hC, rfl⟩
    have hdisc := hD.discr L C Q.base hs hC.1 hC.2.2.1 (hC.2.2.2.trans hD.cells.1.symm)
    rw [nonvanishing_field_char hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T h_mul_le_19 intro_hyp_3
    have cubic_diophantine_bound_for_helper_fn := (cells.height_with_iff.generate L T g C hg h_mul_le_19 hC.1).2 hC.2.2.1
      (range_cover_propagation hD.box.1 intro_hyp_3)
    obtain ⟨C₀, frame_derivative_formula, is_unit_preserved_under_ring_map, hN, hE⟩ :=
      (hbl L g C hC.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, cubic_diophantine_bound_for_helper_fn j w⟩, rfl⟩
    refine ⟨C₀, ⟨frame_derivative_formula, hE hC.2.1, hN hC.2.2.1, ?_⟩, is_unit_preserved_under_ring_map⟩
    rw [← hC.2.2.2, ← is_unit_preserved_under_ring_map]
    rfl
  · intro homogeneous_submodule_as_span
    have hfin := relation_targets_finite cells hg hs hC.1
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, h_solution_exists⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, h_solution_exists.1.2.2.1 ▸ h_solution_exists⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := relation_lifts_along_ring_hom_adic_valuation_main_theorems cells hg hD hC homogeneous_submodule_as_span ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact hahn_series_coefficient_identities.curve_extensionality_hahn_series_coefficient_identities cells.height_with_iff.ring_span_char cells.height_with_iff.relation hg hC hC' hN hN' hr_intro (range_cover_propagation hD.box.1 fun i => congrFun co_intertwining i)
  · have cubic_diophantine_bound_for_helper_fn := (cells.height_with_iff.generate L O.toSubring g D hg h_remainder_11 h_etale_chart_2).2 hDN (range_cover_propagation hD.box.1 co_intertwining)
    obtain ⟨D₀, frame_derivative_formula, is_unit_preserved_under_ring_map, hN, -⟩ :=
      (hbl L g D h_etale_chart_2).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, cubic_diophantine_bound_for_helper_fn j w⟩, rfl⟩
    refine ⟨D₀, frame_derivative_formula, is_unit_preserved_under_ring_map, ?_⟩
    have delta_norm_eq_cell : D₀.cardinality_delta_norm_bounds = cell S := by rw [← hr_intro, ← is_unit_preserved_under_ring_map]; rfl
    rw [nonvanishing_local_ring_char (hD.discr O D₀ S h_remainder_11 frame_derivative_formula (hN hDN) delta_norm_eq_cell)]
    refine exists_congr fun l => ?_
    rw [← is_unit_preserved_under_ring_map, curve_map_commutes_with_evaluation, aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings, ValuationSubring.valuation_eq_one_iff]
    rfl

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure

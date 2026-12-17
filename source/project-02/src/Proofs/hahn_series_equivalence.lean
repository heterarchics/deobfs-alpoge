import Proofs.hypothesis_implication_chain_2

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open Cone integral_covering_and_lifting coefficient_bundle

variable {g n : ℕ}

private theorem equivalence_transitivity_hahn_series_coefficients_and_embeddings (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : integral_covering_and_lifting.chart_compatibility_under_jacobian) {R : Type} [CommRing R] {C C' C'' : step_function_structure_matrix_step_filtration_foundations R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.matroid_isomorphism C' μ Φ) (h' : C'.matroid_isomorphism C'' ν Ψ) : C.matroid_isomorphism C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem equivalence_via_identity_algebra_equiv (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : integral_covering_and_lifting.chart_compatibility_under_jacobian) {R : Type} [CommRing R] {C C' : step_function_structure_matrix_step_filtration_foundations R g}
    (h : C.ring = C'.ring) : C.matroid_isomorphism C' 1 AlgEquiv.refl :=
  ⟨(nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private def power_series_map_add_monoid_hom {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') : R⸨X⸩ →+ R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem ring_inequality_reflects_injective_map (hb : ring_span_characterization) {R K : Type} [CommRing R] [CommRing K] (α : R →+* K)
    (hα : Function.Injective α) {A B : step_function_structure_matrix_step_filtration_foundations R g} (hA : A.good_hypotheses) (hB : B.good_hypotheses)
    (h : (A.map α).ring ≤ (B.map α).ring) : A.ring ≤ B.ring := by
  rw [step_function_structure_matrix_step_filtration_foundations.ring, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : (A.f j).map α ∈ (B.map α).ring :=
    h (((hb R g A hA).2.2.2.2.2.1 K α).2.2.2.1 _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have nested_projection := ((hb R g B hB).2.2.2.2.2.1 K α).1
  have e1 := ((hb K g (B.map α) nested_projection).1 _).1 hmem
  have hinj : Function.Injective (power_series_map_add_monoid_hom α) := by
    intro a b hab
    ext n
    exact hα (congrArg (fun y : K⸨X⸩ => y.coeff n) hab)
  refine ((hb R g B hB).1 _).2 (hinj ?_)
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine e1.trans (finsum_congr fun l => ?_)
  ext n
  simp [power_series_map_add_monoid_hom, step_function_structure_matrix_step_filtration_foundations.map]

private theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (MvPolynomial.aeval y p) = MvPolynomial.aeval (f ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exists_equivalent_normalized_structure (cells : pair_with_step_bound) {O' K' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] [Field K'] [Algebra O' K']
    [IsFractionRing O' K'] (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : O')) {D : step_function_structure_matrix_step_filtration_foundations O' g} (hD : D.good_hypotheses) :
    ∃ (D' : step_function_structure_matrix_step_filtration_foundations O' g) (Φ : O'⸨X⸩ ≃ₐ[O'] O'⸨X⸩), D'.good_hypotheses ∧ D'.sub_equiv_mapped_inductive ∧ IsUnit D'.derivative_product ∧ D.matroid_isomorphism D' 1 Φ := by
  have hb := cells.height_with_iff.ring_span_char
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := cells.height_with_iff.jacobian_groupoid_props
  set α := algebraMap O' K'
  have hα : Function.Injective α := IsFractionRing.injective O' K'
  have adjoin_decomp_result := ((hb O' g D hD).2.2.2.2.2.1 K' α).1
  obtain ⟨D₁, obtain_extra, mv_poly_bounded, h_flatness⟩ := cells.model O' K' g (D.map α) hg adjoin_decomp_result
    (fun j hj => ⟨(D.map α).f j, Algebra.subset_adjoin ⟨j, rfl⟩, (hb K' g _ adjoin_decomp_result).2.1 j hj.1,
      fun n => RingHom.mem_range.2 ⟨_, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => by rw [one_smul]; exact RingHom.mem_range.2 ⟨_, rfl⟩⟩)
  have heq : D.ring = D₁.ring := le_antisymm (ring_inequality_reflects_injective_map hb α hα hD obtain_extra mv_poly_bounded.ge)
    (ring_inequality_reflects_injective_map hb α hα obtain_extra hD mv_poly_bounded.le)
  obtain ⟨b, D', h_solution_exists⟩ := cells.conjugation_mod_ideal_lift O' g D₁ hg h_j_bound_5 obtain_extra h_flatness
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := h_solution_exists
  have h := equivalence_transitivity_hahn_series_coefficients_and_embeddings nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (equivalence_via_identity_algebra_equiv nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : extended_curve_data R g n) :
    (M.map ρ).indicator_map = ρ ∘ M.indicator_map := by
  funext p
  cases p <;> rfl

private theorem module_map_map_compat {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (M : extended_curve_data R g n) : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := rfl

private theorem map_preserves_property_hahn_series_coefficients_and_embeddings {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M : extended_curve_data R g n}
    (h : M.degree_preservation_with_transcendental) : (M.map ρ).degree_preservation_with_transcendental := by
  intro L _ _ ρ₀
  rw [module_map_map_compat]
  simpa using h L (ρ₀.comp ρ)

private theorem matrix_map_preserves_support (hb : ring_span_characterization) (hml : matrix_completeness_property) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] (ρ : R →+* R') {M : extended_curve_data R g n} {S₀ : Finset ℕ} (h : M.period_matrix_structure S₀) : (M.map ρ).period_matrix_structure S₀ :=
  ⟨⟨((hb R g M.tostep_function_structure_matrix_step_filtration_foundations h.1.1).2.2.2.2.2.1 R' ρ).1,
    fun j w hw => by show ρ (M.c j w) = 0; rw [h.1.2.1 j w hw, map_zero],
    ((hb R g M.tostep_function_structure_matrix_step_filtration_foundations h.1.1).2.2.2.2.2.1 R' ρ).2.2.1 h.1.2.2.1, h.1.2.2.2⟩,
    ((hml R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩

private theorem equivalence_implies_system_relation {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → index_type_resolution_approximation_system n}
    {cell : Fin Q.r → Finset ℕ} (hQ : system_compatibility g n S₀ Q co cell) {M M' : extended_curve_data L g n} {μ : Lˣ}
    (hs : M.scale_constraints μ M') : M'.indicator_map ∘ co = Q.loc_scale (μ : L) (M.indicator_map ∘ co) := by
  funext p
  simp only [Function.comp_apply, System.loc_scale]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem equivalence_preserved_under_ring_map_v2 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M M' : extended_curve_data R g n}
    {μ : Rˣ} (hs : M.scale_constraints μ M') : (M.map ρ).scale_constraints (Units.map (ρ : R →* R') μ) (M'.map ρ) := by
  refine ⟨hs.1, fun p => ?_⟩
  rw [map_coeff_composition, map_coeff_composition, Function.comp_apply, Function.comp_apply, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem equivalence_symmetric_inverse {R : Type} [CommRing R] {M M' : extended_curve_data R g n} {μ : Rˣ} (hs : M.scale_constraints μ M') :
    M'.scale_constraints μ⁻¹ M := by
  refine ⟨hs.1.symm, fun p => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem equivalence_preserves_membership (hml : matrix_completeness_property) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → index_type_resolution_approximation_system n} {cell : Fin Q.r → Finset ℕ} (hQ : system_compatibility g n S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {M M' : extended_curve_data L g n} (hM : M.period_matrix_structure S₀) (hM' : M'.period_matrix_structure S₀) {μ : Lˣ} (hs : M.scale_constraints μ M')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.triple_from_pair (M.indicator_map ∘ co)) :
    (z.1, Q.loc_scale (μ : L) z.2) ∈ Q.triple_from_pair (M'.indicator_map ∘ co) := by
  obtain ⟨b, D, h_solution_exists, hDz⟩ := (hQ.triple_from_pair L M hM z).1 hz
  obtain ⟨D', -, -, hDs, -, -⟩ := (hml L g n D hg h_solution_exists.2.1).2.1 μ
  obtain ⟨b', hb'⟩ := (hml L g n M hg hM.2).2.2.2.2.1 μ M' D D' (cell z.1) b hs hDs h_solution_exists
  refine (hQ.triple_from_pair L M' hM' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact equivalence_implies_system_relation hQ hDs

private theorem equivalence_preserves_property (hb : ring_span_characterization) (hml : matrix_completeness_property) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → index_type_resolution_approximation_system n} {cell : Fin Q.r → Finset ℕ} (hQ : system_compatibility g n S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {M M' : extended_curve_data E g n} (hM : M.period_matrix_structure S₀) (hM' : M'.period_matrix_structure S₀) {μ : Eˣ} (hs : M.scale_constraints μ M')
    (h : Q.bounded_orbit_point (M.indicator_map ∘ co)) : Q.bounded_orbit_point (M'.indicator_map ∘ co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  rw [← Function.comp_assoc, ← map_coeff_composition] at hz
  have h1 := equivalence_preserves_membership hml hg hQ (matrix_map_preserves_support hb hml hg ρ hM') (matrix_map_preserves_support hb hml hg ρ hM)
    (equivalence_symmetric_inverse (equivalence_preserved_under_ring_map_v2 ρ hs)) hz
  rw [map_coeff_composition, Function.comp_assoc] at h1
  obtain ⟨z', hz', z_decomposition⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.loc_scale (μ : E) z'.2), equivalence_preserves_membership hml hg hQ hM hM' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj z_decomposition
  refine Prod.ext e1 (funext fun p => ?_)
  have eval_one_neg_three_sum_twelve := congrFun e2 p
  simp only [System.loc_scale, Function.comp_apply, map_mul, map_zpow₀] at eval_one_neg_three_sum_twelve ⊢
  rw [← eval_one_neg_three_sum_twelve]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem main_theorem_hahn_series_coefficients_and_embeddings_2 : implication_main_hypotheses_to_good_outside_finite_set := by
  intro main_hypothesis_bundle_assembled intertwining_structured_decomposition_partition_3 hml _ g n S₀ Q co cell hg hQ F _ _ M S hM cone_satisfaction E _ _ _ _ hsplit v frame_derivative_formula hW
  have hb := main_hypothesis_bundle_assembled.cells.height_with_iff.ring_span_char
  have hvu : v ∈ adelic_structure.gen_set_at_j E (Set.univ : Set (FinitePlace F)) := by
    rw [((main_hypothesis_bundle_assembled.tensor_add_subgroup_closure.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ adelic_structure.gen_set_at_j E {w} := ⟨w, rfl, hw⟩
  have w_in_s : w ∉ S := fun w_in_s => frame_derivative_formula ⟨w, w_in_s, hw⟩
  have hcomp := (main_hypothesis_bundle_assembled.tensor_add_subgroup_closure.2.2.1 F E).2.2 w v hvw
  have factorial_ne_zero_2 : small g ≠ 0 := Nat.factorial_ne_zero _
  have w_small_g_eq_one : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.degree_constraints.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, h_norm_bound_6, hiso⟩ := cone_satisfaction w w_in_s
  have h_small_g_unit_2 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, w_small_g_eq_one, inv_one]
    · simp [factorial_ne_zero_2]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, complex_sign_to_zmod2⟩ :=
    main_hypothesis_bundle_assembled.quotient_formally_unramified_five_adic_dvr_construction F E w O hO v hvw
  have : CharZero L := charZero_of_injective_ringHom ι.injective
  have hθ : (τ.comp (algebraMap O' K')).comp ρ = (ι.comp (algebraMap F E)).comp O.subtype := by
    ext a
    have e1 := DFunLike.congr_fun h1 a
    have e2 := DFunLike.congr_fun h2 (a : F)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1]
    exact e2
  set κ : F →+* L := ι.comp (algebraMap F E)
  set σ : O' →+* L := τ.comp (algebraMap O' K')
  have h_valuation_bound_9 : (D.map ρ).good_hypotheses := ((hml O g n D hg hD).2.2.2.2.2.2 O' ρ).1
  have is_unit_small : IsUnit (small g : O') := by simpa using h_small_g_unit_2.map ρ
  obtain ⟨Dc, Φ, hdc_2, normalized_structure, equiv_normalized, h_final_3⟩ := exists_equivalent_normalized_structure (K' := K') main_hypothesis_bundle_assembled.cells hg is_unit_small h_valuation_bound_9.1
  have h_cone_admissibility : ∀ i, ∃ p', is_cone_point Dc p' ∧ ∀ j, (D.map ρ).val i j = gen_element_of_index_schanuel_main_existence p' (Φ ((D.map ρ).f j)) := fun i =>
    (((intertwining_structured_decomposition_partition_3 O' g (D.map ρ).tostep_function_structure_matrix_step_filtration_foundations h_valuation_bound_9.1).2 _ (h_valuation_bound_9.2 i)).2.2.2.2.2 Dc 1 Φ hdc_2 h_final_3).1.exists
  choose residue_field_eval h_selector_def using h_cone_admissibility
  let complexified_derivative_map : extended_curve_data O' g n := ⟨Dc, residue_field_eval⟩
  have h_derivative_extension : complexified_derivative_map.good_hypotheses := ⟨hdc_2, fun i => (h_selector_def i).1⟩
  have h_matroid_iso_4 : (D.map ρ).matroid_isomorphism complexified_derivative_map 1 Φ := ⟨h_final_3, fun i j => (h_selector_def i).2 j⟩
  have h_degree_preservation : complexified_derivative_map.degree_preservation_with_transcendental :=
    ((hml O' g n (D.map ρ) hg h_valuation_bound_9).2.2.2.1 complexified_derivative_map 1 Φ h_derivative_extension h_matroid_iso_4).2.1 (map_preserves_property_hahn_series_coefficients_and_embeddings ρ h_norm_bound_6)
  obtain ⟨Sc, hSc⟩ : complexified_derivative_map.cardinality_delta_norm_bounds ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨hdc_2.card, hdc_2.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (complexified_derivative_map.indicator_map ∘ co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' complexified_derivative_map Sc is_unit_small h_derivative_extension normalized_structure hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with h_q_pow_le_rho
    have hic := (h_degree_preservation _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra norm_sq_eq_3
    apply hl
    have hm : MvPolynomial.aeval (complexified_derivative_map.indicator_map ∘ co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 norm_sq_eq_3
    rw [h_q_pow_le_rho, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨M₁, Φ₁, hM₁, hs, h_aux_property, h_48⟩ := (hml F g n M hg hM.2).2.1 μ
  have h_modular_form : M₁.period_matrix_structure S₀ := h_48 S₀ hM
  have mul_vec_eq_zero := (hml F g n M hg hM.2).2.2.2.2.2.2 L κ
  have h_main_ineq := (hml F g n M₁ hg hM₁).2.2.2.2.2.2 L κ
  obtain ⟨term_pufgwq, ha⟩ := mul_vec_eq_zero.2.2 M₁ μ Φ₁ hM₁ h_aux_property
  have closed_under_d : (D.map O.subtype).good_hypotheses := ((hml O g n D hg hD).2.2.2.2.2.2 F O.subtype).1
  obtain ⟨h_isomorphism_2, hb'⟩ := mul_vec_eq_zero.2.2 _ μ Ψ closed_under_d hiso
  rw [module_map_map_compat, ← hθ, ← module_map_map_compat] at hb'
  have hml_apply := ((hml O' g n (D.map ρ) hg h_valuation_bound_9).2.2.2.2.2.2 L σ)
  obtain ⟨h_derivative_bound_2, hc⟩ := hml_apply.2.2 complexified_derivative_map 1 Φ h_derivative_extension h_matroid_iso_4
  have h_derivative_bound := ((hml O' g n complexified_derivative_map hg h_derivative_extension).2.2.2.2.2.2 L σ).1
  have ha' := ((hml L g n (M.map κ) hg mul_vec_eq_zero.1).2.2.2.1 _ _ _ h_main_ineq.1 ha).1
  have complexification_tensor_lift := ((hml L g n (M₁.map κ) hg h_main_ineq.1).2.2.2.1 _ _ _ mul_vec_eq_zero.1 ha').2.2.2 _ _ _ hml_apply.1 hb'
  have hL := ((hml L g n (M₁.map κ) hg h_main_ineq.1).2.2.2.1 _ _ _ hml_apply.1 complexification_tensor_lift).2.2.2 _ _ _ h_derivative_bound hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have matrix_map_support := matrix_map_preserves_support hb hml hg κ h_modular_form
  have h_small_g_unit : IsUnit (small g : L) := (Nat.cast_ne_zero.2 factorial_ne_zero_2).isUnit
  have h_sigma_bound_3 := (hb O' g Dc hdc_2).2.2.2.2.2.1 L σ
  obtain ⟨bL, hbL, lift_seq_exists⟩ := (main_hypothesis_bundle_assembled.cells.unique_lift_x L g (M₁.map κ).tostep_function_structure_matrix_step_filtration_foundations hg h_small_g_unit matrix_map_support.1.1).2
    (complexified_derivative_map.map σ).tostep_function_structure_matrix_step_filtration_foundations _ h_sigma_bound_3.1 hL.1 (h_sigma_bound_3.2.2.1 normalized_structure).1
  have h_valid_transition : (M₁.map κ).valid_transition (cell Sc) bL (complexified_derivative_map.map σ) := by
    rw [hSc]
    refine ⟨⟨hbL, h_sigma_bound_3.2.2.1 normalized_structure, ?_⟩, h_derivative_bound, _, hL, lift_seq_exists⟩
    show IsUnit (Dc.map σ).derivative_product
    rw [h_sigma_bound_3.2.1]
    exact equiv_normalized.map σ
  have h_cone_membership : (Sc, (complexified_derivative_map.map σ).indicator_map ∘ co) ∈ Q.triple_from_pair ((M₁.map κ).indicator_map ∘ co) :=
    (hQ.triple_from_pair L _ matrix_map_support _).2 ⟨bL, complexified_derivative_map.map σ, h_valid_transition, rfl⟩
  rw [map_coeff_composition κ M₁, Function.comp_assoc] at h_cone_membership
  have h_bounded_orbit : Q.bounded_orbit_point ((M.map (algebraMap F E)).indicator_map ∘ co) := by
    rw [map_coeff_composition, Function.comp_assoc]; exact hsplit
  have h_card_eq_min := equivalence_preserves_property hb hml hg hQ (matrix_map_preserves_support hb hml hg (algebraMap F E) hM)
    (matrix_map_preserves_support hb hml hg (algebraMap F E) h_modular_form) (equivalence_preserved_under_ring_map_v2 (algebraMap F E) hs) h_bounded_orbit
  rw [map_coeff_composition, Function.comp_assoc] at h_card_eq_min
  obtain ⟨z, hz, z_decomposition⟩ := h_card_eq_min L ι _ h_cone_membership
  obtain ⟨coordinate_satisfies_H, hz2⟩ := Prod.mk.inj z_decomposition
  have indicator_map_eq_tau : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (complexified_derivative_map.indicator_map (co p))) := fun p =>
    (congrFun hz2 p).symm.trans (congrFun (map_coeff_composition σ complexified_derivative_map) (co p))
  have hx : Q.loc_scale (μ : F) (M.indicator_map ∘ co) = M₁.indicator_map ∘ co := (equivalence_implies_system_relation hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((complex_sign_to_zmod2 _ _ (indicator_map_eq_tau p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (complexified_derivative_map.indicator_map ∘ co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have h_partition : ι a = τ (algebraMap O' K' u) := by
      rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems, ← coordinate_satisfies_H, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems, map_coeff_composition]
      rfl
    have imaginary_part_inequality : v a ≤ 1 := ((complex_sign_to_zmod2 _ _ h_partition).1).2 (RingHom.mem_range.2 ⟨u, rfl⟩)
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_partition
      exact (hl.map (τ.comp (algebraMap O' K'))).ne_zero h_partition.symm
    have h_card_le_7 : ι a⁻¹ = τ (algebraMap O' K' ↑hl.unit⁻¹) := by
      rw [map_units_inv, IsUnit.unit_spec, map_inv₀, map_inv₀, h_partition]
    have hai : v a⁻¹ ≤ 1 := ((complex_sign_to_zmod2 _ _ h_card_le_7).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩)
    have H_product_rule : v a * v a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hane, map_one]
    exact le_antisymm imaginary_part_inequality (by nlinarith [apply_nonneg v a, apply_nonneg v a⁻¹])
  · intro a ha
    have hT : IntermediateField.adjoin F (Set.range z.2) ≤ ((τ.fieldRange).comap ι).toIntermediateField
        (fun c => (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨ρ' c, DFunLike.congr_fun h2 c⟩)) :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨p, rfl⟩
        exact (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨_, (indicator_map_eq_tau p).symm⟩))
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 ((Subfield.mem_comap).1 (hT ha))
    exact (complex_sign_to_zmod2 a b hb.symm).2

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

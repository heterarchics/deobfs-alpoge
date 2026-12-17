import Proofs.adic_valuation_chain

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
open Cone coefficient_bundle

variable {g : ℕ}

private theorem coeff_map_commutes_adic_valuation_main_theorems {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : step_function_structure_matrix_step_filtration_foundations R g) (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem hahn_map_composition {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (C : step_function_structure_matrix_step_filtration_foundations R g) : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem unit_discriminant_preserved {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C : step_function_structure_matrix_step_filtration_foundations R g}
    (h : C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R)) : (C.map ρ).discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R') := by
  intro L _ _ ρ₀
  rw [hahn_map_composition]
  simpa using h L (ρ₀.comp ρ)

private theorem iso_composition_transitive (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : chart_compatibility_under_jacobian) {R : Type} [CommRing R] {C C' C'' : step_function_structure_matrix_step_filtration_foundations R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.matroid_isomorphism C' μ Φ) (h' : C'.matroid_isomorphism C'' ν Ψ) : C.matroid_isomorphism C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem iso_inverse_symm (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : chart_compatibility_under_jacobian) {R : Type} [CommRing R] {C C' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.matroid_isomorphism C' μ Φ) : C'.matroid_isomorphism C μ⁻¹ Φ.symm := by
  refine ⟨(((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat R).2 μ).2 Φ h.1).1, ?_⟩
  have e : ((Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩).comp (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) = AlgHom.id R _ := by
    ext y; simp
  rw [← h.2, Subalgebra.map_map, e, Subalgebra.map_id]

private theorem equivalence_reflexive_adic_valuation_main_theorems (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : chart_compatibility_under_jacobian) {R : Type} [CommRing R] {C C' : step_function_structure_matrix_step_filtration_foundations R g}
    (h : C.ring = C'.ring) : C.matroid_isomorphism C' 1 AlgEquiv.refl :=
  ⟨(nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private theorem equivalence_base_change (hb : ring_span_characterization) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : chart_compatibility_under_jacobian) {R R' : Type} [CommRing R] [CommRing R']
    (ρ : R →+* R') {C C' : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hC' : C'.good_hypotheses) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.matroid_isomorphism C' μ Φ) : ∃ Φ', (C.map ρ).matroid_isomorphism (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h1, h2⟩ := (((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hb R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h1 h2⟩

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
  have field_extract := ((hb O' g D₁ obtain_extra).2.2.2.2.2.1 K' α).1
  have heq : D.ring = D₁.ring := le_antisymm (ring_inequality_reflects_injective_map hb α hα hD obtain_extra mv_poly_bounded.ge)
    (ring_inequality_reflects_injective_map hb α hα obtain_extra hD mv_poly_bounded.le)
  obtain ⟨b, D', h_solution_exists⟩ := cells.conjugation_mod_ideal_lift O' g D₁ hg h_j_bound_5 obtain_extra h_flatness
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := h_solution_exists
  have h := iso_composition_transitive nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (equivalence_reflexive_adic_valuation_main_theorems nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem coordinate_transformation_under_equivalence {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hQ : system_compatibility g S₀ Q co cell) {C C' : step_function_structure_matrix_step_filtration_foundations L g} {μ : Lˣ} (hs : C.scale_constraints μ C') :
    C'.pad_with_one co = Q.loc_scale (μ : L) (C.pad_with_one co) := by
  funext p
  simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one, System.loc_scale]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem equivalence_preserved_under_ring_map_v2 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C C' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ}
    (hs : C.scale_constraints μ C') : (C.map ρ).scale_constraints (Units.map (ρ : R →* R') μ) (C'.map ρ) := by
  refine ⟨hs.1, fun j w => ?_⟩
  rw [coeff_map_commutes_adic_valuation_main_theorems, coeff_map_commutes_adic_valuation_main_theorems, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem equivalence_symmetric_inverse {R : Type} [CommRing R] {C C' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} (hs : C.scale_constraints μ C') :
    C'.scale_constraints μ⁻¹ C := by
  refine ⟨hs.1.symm, fun j w => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem matrix_map_preserves_support (hb : ring_span_characterization) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    {C : step_function_structure_matrix_step_filtration_foundations R g} {S₀ : Finset ℕ} (h : C.period_matrix_structure S₀) : (C.map ρ).period_matrix_structure S₀ :=
  ⟨((hb R g C h.1).2.2.2.2.2.1 R' ρ).1, fun j w hw => by rw [coeff_map_commutes_adic_valuation_main_theorems, h.2.1 j w hw, map_zero],
    ((hb R g C h.1).2.2.2.2.2.1 R' ρ).2.2.1 h.2.2.1, h.2.2.2⟩

private theorem equivalence_preserves_membership (hb : ring_span_characterization) (eval2_homogeneous_scaling_compatible_embedding_lifting : coherent_pair_property) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : system_compatibility g S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {C C' : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.period_matrix_structure S₀) (hC' : C'.period_matrix_structure S₀) {μ : Lˣ} (hs : C.scale_constraints μ C')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.triple_from_pair (C.pad_with_one co)) :
    (z.1, Q.loc_scale (μ : L) z.2) ∈ Q.triple_from_pair (C'.pad_with_one co) := by
  obtain ⟨b, D, h_solution_exists, hDz⟩ := (hQ.triple_from_pair L C hC z).1 hz
  obtain ⟨D', -, -, hDs, -⟩ := (hb L g D h_solution_exists.1.2.1).2.2.2.2.1 μ
  obtain ⟨b', hb'⟩ := (eval2_homogeneous_scaling_compatible_embedding_lifting L g C D hg hC.1).1 μ C' D' (cell z.1) b hs hDs h_solution_exists
  refine (hQ.triple_from_pair L C' hC' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact coordinate_transformation_under_equivalence hQ hDs

private theorem equivalence_preserves_property (hb : ring_span_characterization) (eval2_homogeneous_scaling_compatible_embedding_lifting : coherent_pair_property) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : system_compatibility g S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {C C' : step_function_structure_matrix_step_filtration_foundations E g} (hC : C.period_matrix_structure S₀) (hC' : C'.period_matrix_structure S₀) {μ : Eˣ} (hs : C.scale_constraints μ C')
    (h : Q.bounded_orbit_point (C.pad_with_one co)) : Q.bounded_orbit_point (C'.pad_with_one co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  have h1 := equivalence_preserves_membership hb eval2_homogeneous_scaling_compatible_embedding_lifting hg hQ (matrix_map_preserves_support hb ρ hC') (matrix_map_preserves_support hb ρ hC)
    (equivalence_symmetric_inverse (equivalence_preserved_under_ring_map_v2 ρ hs)) (z := z) hz
  obtain ⟨z', hz', z_decomposition⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.loc_scale (μ : E) z'.2), equivalence_preserves_membership hb eval2_homogeneous_scaling_compatible_embedding_lifting hg hQ hC hC' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj z_decomposition
  refine Prod.ext e1 (funext fun p => ?_)
  have eval_one_neg_three_sum_twelve := congrFun e2 p
  simp only [System.loc_scale, Function.comp_apply, map_mul, map_zpow₀] at eval_one_neg_three_sum_twelve ⊢
  rw [← eval_one_neg_three_sum_twelve]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem main_theorem_placeholder_adic_valuation_main_theorems : extended_chain_implies_derivation_valuation_ring_preservation := by
  intro tensor_add_subgroup_closure cells eval2_homogeneous_scaling_compatible_embedding_lifting _ formally_unramified_quotient_subalgebra g S₀ Q co cell hg hQ F _ _ C S hC cone_satisfaction E _ _ _ _ hsplit v frame_derivative_formula hW
  have hb := cells.height_with_iff.ring_span_char
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := cells.height_with_iff.jacobian_groupoid_props
  have hvu : v ∈ adelic_structure.gen_set_at_j E (Set.univ : Set (FinitePlace F)) := by
    rw [((tensor_add_subgroup_closure.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ adelic_structure.gen_set_at_j E {w} := ⟨w, rfl, hw⟩
  have w_in_s : w ∉ S := fun w_in_s => frame_derivative_formula ⟨w, w_in_s, hw⟩
  have hcomp := (tensor_add_subgroup_closure.2.2.1 F E).2.2 w v hvw
  have factorial_ne_zero_2 : small g ≠ 0 := Nat.factorial_ne_zero _
  have w_small_g_eq_one : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.degree_constraints.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, h_norm_bound_6, hiso⟩ := cone_satisfaction w w_in_s
  have h_small_g_unit_2 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, w_small_g_eq_one, inv_one]
    · simp [factorial_ne_zero_2]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, complex_sign_to_zmod2⟩ := formally_unramified_quotient_subalgebra F E w O hO v hvw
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
  have h_valuation_bound_9 := ((hb O g D hD).2.2.2.2.2.1 O' ρ).1
  have is_unit_small : IsUnit (small g : O') := by simpa using h_small_g_unit_2.map ρ
  obtain ⟨complexified_derivative_map, Φ, h_derivative_extension, phi_bound_2, h_equiv_6, h_matroid_iso_4⟩ := exists_equivalent_normalized_structure (K' := K') cells hg is_unit_small h_valuation_bound_9
  have h_degree_preservation : complexified_derivative_map.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : O') :=
    (eval2_homogeneous_scaling_compatible_embedding_lifting O' g (D.map ρ) complexified_derivative_map hg h_valuation_bound_9).2.1 1 Φ h_derivative_extension h_matroid_iso_4 (unit_discriminant_preserved ρ h_norm_bound_6)
  obtain ⟨Sc, hSc⟩ : complexified_derivative_map.cardinality_delta_norm_bounds ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨h_derivative_extension.card, h_derivative_extension.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (complexified_derivative_map.pad_with_one co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' complexified_derivative_map Sc is_unit_small h_derivative_extension phi_bound_2 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with h_q_pow_le_rho
    have hic := (h_degree_preservation _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra norm_sq_eq_3
    apply hl
    have hm : MvPolynomial.aeval (complexified_derivative_map.pad_with_one co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 norm_sq_eq_3
    rw [h_q_pow_le_rho, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨C₁, Φ₁, hC₁, hs, h_aux_property, -, -, hn₁, he₁⟩ := (hb F g C hC.1).2.2.2.2.1 μ
  have modular_form_struct : C₁.period_matrix_structure S₀ := ⟨hC₁, he₁ hC.2.1, hn₁ hC.2.2.1, hs.1.trans hC.2.2.2⟩
  obtain ⟨term_pufgwq, ha⟩ := equivalence_base_change hb nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat κ hC.1 hC₁ h_aux_property
  have closed_under_d := ((hb O g D hD).2.2.2.2.2.1 F O.subtype).1
  obtain ⟨h_isomorphism_2, hb'⟩ := equivalence_base_change hb nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat κ hC.1 closed_under_d hiso
  rw [hahn_map_composition, ← hθ, ← hahn_map_composition] at hb'
  obtain ⟨h_derivative_bound_2, hc⟩ := equivalence_base_change hb nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat σ h_valuation_bound_9 h_derivative_extension h_matroid_iso_4
  have hL := iso_composition_transitive nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (iso_composition_transitive nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (iso_inverse_symm nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ha) hb') hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have map_preserves_support_2 := matrix_map_preserves_support hb κ modular_form_struct
  have h_small_g_unit : IsUnit (small g : L) := (Nat.cast_ne_zero.2 factorial_ne_zero_2).isUnit
  obtain ⟨bL, hbL, -⟩ := (cells.unique_lift_x L g (C₁.map κ) hg h_small_g_unit map_preserves_support_2.1).2 (complexified_derivative_map.map σ) _
    ((hb O' g complexified_derivative_map h_derivative_extension).2.2.2.2.2.1 L σ).1 hL (((hb O' g complexified_derivative_map h_derivative_extension).2.2.2.2.2.1 L σ).2.2.1 phi_bound_2).1
  have h_valid_transition : (C₁.map κ).valid_transition (cell Sc) bL (complexified_derivative_map.map σ) := by
    rw [hSc]
    refine ⟨hbL, ((hb O' g complexified_derivative_map h_derivative_extension).2.2.2.2.2.1 L σ).2.2.1 phi_bound_2, ?_⟩
    rw [((hb O' g complexified_derivative_map h_derivative_extension).2.2.2.2.2.1 L σ).2.1]
    exact h_equiv_6.map σ
  have h_cone_membership : (Sc, (complexified_derivative_map.map σ).pad_with_one co) ∈ Q.triple_from_pair ((C₁.map κ).pad_with_one co) :=
    (hQ.triple_from_pair L _ map_preserves_support_2 _).2 ⟨bL, complexified_derivative_map.map σ, h_valid_transition, rfl⟩
  have h_card_eq_min := equivalence_preserves_property hb eval2_homogeneous_scaling_compatible_embedding_lifting hg hQ (matrix_map_preserves_support hb (algebraMap F E) hC)
    (matrix_map_preserves_support hb (algebraMap F E) modular_form_struct) (equivalence_preserved_under_ring_map_v2 (algebraMap F E) hs) hsplit
  obtain ⟨z, hz, z_decomposition⟩ := h_card_eq_min L ι _ h_cone_membership
  obtain ⟨coordinate_satisfies_H, hz2⟩ := Prod.mk.inj z_decomposition
  have indicator_map_eq_tau : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (complexified_derivative_map.pad_with_one co p)) := fun p => (congrFun hz2 p).symm
  have hx : Q.loc_scale (μ : F) (C.pad_with_one co) = C₁.pad_with_one co := (coordinate_transformation_under_equivalence hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((complex_sign_to_zmod2 _ _ (indicator_map_eq_tau p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (complexified_derivative_map.pad_with_one co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have h_partition : ι a = τ (algebraMap O' K' u) := by
      rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems, ← coordinate_satisfies_H, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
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

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure

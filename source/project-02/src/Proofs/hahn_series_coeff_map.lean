import Proofs.hypothesis_implication_chain_2
import Proofs.hahn_series_coefficients_5

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting (step_function_structure_matrix_step_filtration_foundations small)

variable {g n : ℕ}

private theorem map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : extended_curve_data R g n) :
    (M.map ρ).indicator_map = ρ ∘ M.indicator_map := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem module_eq_of_tower_val {R : Type} [CommRing R] {M M' : extended_curve_data R g n} (h₁ : M.tostep_function_structure_matrix_step_filtration_foundations = M'.tostep_function_structure_matrix_step_filtration_foundations)
    (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  cases h₁
  cases h₂
  rfl

private theorem aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem inverse_series_map_injective {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    (p : ℕ → R) (y : R⸨X⸩) : gen_element_of_index_schanuel_main_existence (ρ ∘ p) (y.map ρ) = ρ (gen_element_of_index_schanuel_main_existence p y) := by
  unfold gen_element_of_index_schanuel_main_existence
  refine (finsum_congr fun l => ?_).trans (ρ.toAddMonoidHom.map_finsum_of_injective hρ _).symm
  simp [HahnSeries.map_coeff]

private theorem system_solution_ring_hom_reflect {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C : step_function_structure_matrix_step_filtration_foundations R g} {p : ℕ → R} (h : is_cone_point (C.map ρ) (ρ ∘ p)) : is_cone_point C p := by
  obtain ⟨h0, sieve_nonzero_cond, hmul⟩ := h
  refine ⟨hρ (by rw [map_one]; exact h0), fun j hj => hρ (by rw [map_zero]; exact sieve_nonzero_cond j hj), fun a b => hρ ?_⟩
  have hm : (C.f a * C.f b).map ρ = (C.map ρ).f a * (C.map ρ).f b := HahnSeries.map_mul (ρ : R →ₙ+* R')
  rw [map_mul, ← inverse_series_map_injective hρ, hm]
  exact hmul a b

private theorem range_cover_propagation {N : ℕ} {co : Fin N → index_type_resolution_approximation_system n} (h : Set.range co = full_index_range g n)
    {P : index_type_resolution_approximation_system n → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ full_index_range g n, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem left_injection_in_target_set {p : ℕ × ℤ} (hp : p ∈ integral_covering_and_lifting.full_index_range g) : (Sum.inl p : index_type_resolution_approximation_system n) ∈ full_index_range g n :=
  Finset.inl_mem_disjSum.2 hp

private theorem right_injection_in_target_set (i : Fin n) {j : ℕ} (hj : j ∈ Set.Icc 1 (4 * g + 1)) :
    (Sum.inr (i, j) : index_type_resolution_approximation_system n) ∈ full_index_range g n :=
  Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj⟩)

private theorem nonvanishing_alg_closed_char {R : Type} [CommRing R] {M : extended_curve_data R g n} {ι : Type} {δ : ι → R}
    (h : M.discriminant_divisibility_discriminant_fiber_algebra δ) : (M.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem nonvanishing_field_char {L : Type} [Field L] {M : extended_curve_data L g n} {ι : Type} {δ : ι → L}
    (h : M.discriminant_divisibility_discriminant_fiber_algebra δ) : (M.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [nonvanishing_alg_closed_char h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem nonvanishing_local_ring_char {O : Type} [CommRing O] [IsLocalRing O] {M : extended_curve_data O g n} {ι : Type}
    {δ : ι → O} (h : M.discriminant_divisibility_discriminant_fiber_algebra δ) : (M.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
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

private theorem module_eq_of_data_agreement (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) (hg : 0 < g) {L : Type} [Field L]
    [CharZero L] {M M' : extended_curve_data L g n} (hM : M.good_hypotheses) (hM' : M'.good_hypotheses) (hN : M.sub_equiv_mapped_inductive) (hN' : M'.sub_equiv_mapped_inductive)
    (hr_intro : M.cardinality_delta_norm_bounds = M'.cardinality_delta_norm_bounds) (height_product_bound_height_invariance_and_dependence : ∀ p ∈ full_index_range g n, M.indicator_map p = M'.indicator_map p) : M = M' := by
  have hc : M.tostep_function_structure_matrix_step_filtration_foundations = M'.tostep_function_structure_matrix_step_filtration_foundations :=
    integral_covering_and_lifting.zeta_function_structure.hahn_series_coefficient_identities.curve_extensionality_hahn_series_coefficient_identities cells.height_with_iff.ring_span_char cells.height_with_iff.relation hg hM.1 hM'.1 hN hN'
      hr_intro fun p hp => height_product_bound_height_invariance_and_dependence (Sum.inl p) (left_injection_in_target_set hp)
  refine module_eq_of_tower_val hc (funext fun i => ?_)
  obtain ⟨-, h_cone_admissibility⟩ := embedding_structure_valuation_independence_properties L g M.tostep_function_structure_matrix_step_filtration_foundations hM.1
  have hp' : is_cone_point M.tostep_function_structure_matrix_step_filtration_foundations (M'.val i) := by rw [hc]; exact hM'.2 i
  exact ((h_cone_admissibility (M.val i) (hM.2 i)).2.2.1 (M'.val i) hp' fun j hj =>
    (height_product_bound_height_invariance_and_dependence (Sum.inr (i, j)) (right_injection_in_target_set i hj)).symm).symm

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

private theorem map_preserves_reduction (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hg : 0 < g) {C : step_function_structure_matrix_step_filtration_foundations R g} (hs : IsUnit (small g : R)) (hC : C.good_hypotheses) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : step_function_structure_matrix_step_filtration_foundations R g} (h : C.valid_transition S b D) : (C.map ρ).valid_transition S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, is_unit_preserved_under_ring_map, -⟩ := cells.height_with_iff.ring_span_char R g D hst.2.1
  refine ⟨((cells.unique_lift_x R g C hg hs hC).1 S b D hst).2.2 R' ρ, (is_unit_preserved_under_ring_map R' ρ).2.2.1 hN, ?_⟩
  rw [(is_unit_preserved_under_ring_map R' ρ).2.1]
  exact hj.map ρ

private theorem relation_targets_finite (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {L : Type} [Field L] (hg : 0 < g)
    (hs : IsUnit (small g : L)) {C : step_function_structure_matrix_step_filtration_foundations L g} (hC : C.good_hypotheses) : {D : step_function_structure_matrix_step_filtration_foundations L g | ∃ S b, C.valid_transition S b D}.Finite := by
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

private theorem matrix_relation_targets_finite (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) {L : Type} [Field L]
    (hg : 0 < g) (hs : IsUnit (small g : L)) {M : extended_curve_data L g n} (hM : M.good_hypotheses) :
    {D : extended_curve_data L g n | ∃ S b, M.valid_transition S b D}.Finite := by
  refine Set.Finite.of_finite_image (f := extended_curve_data.tostep_function_structure_matrix_step_filtration_foundations) ((relation_targets_finite cells hg hs hM.1).subset ?_) ?_
  · rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
    exact ⟨S, b, hD.1⟩
  · rintro D₁ ⟨S₁, b₁, h₁⟩ D₂ ⟨S₂, b₂, h₂⟩ hc
    obtain ⟨Φ₁, hΦ₁, -⟩ := h₁.2.2
    obtain ⟨Φ₂, hΦ₂, -⟩ := h₂.2.2
    have h_matroid_iso : M.tostep_function_structure_matrix_step_filtration_foundations.matroid_isomorphism D₁.tostep_function_structure_matrix_step_filtration_foundations 1 Φ₂ := by rw [hc]; exact hΦ₂.1
    have hΦ : Φ₁ = Φ₂ := (cells.automorphism_ext_field L g M.tostep_function_structure_matrix_step_filtration_foundations 1 hM.1).1 D₁.tostep_function_structure_matrix_step_filtration_foundations Φ₁ Φ₂ hg hs.ne_zero hΦ₁.1 h_matroid_iso
    subst hΦ
    refine module_eq_of_tower_val hc (funext fun i => ?_)
    obtain ⟨-, h_cone_admissibility⟩ := embedding_structure_valuation_independence_properties L g M.tostep_function_structure_matrix_step_filtration_foundations hM.1
    have hp₂ : is_cone_point D₁.tostep_function_structure_matrix_step_filtration_foundations (D₂.val i) := by rw [hc]; exact h₂.2.1.2 i
    exact ((h_cone_admissibility (M.val i) (hM.2 i)).2.2.2.2.2 D₁.tostep_function_structure_matrix_step_filtration_foundations 1 Φ₁ h₁.2.1.1 hΦ₁.1).1.unique
      ⟨h₁.2.1.2 i, hΦ₁.2 i⟩ ⟨hp₂, hΦ₂.2 i⟩

private theorem relation_lifts_along_ring_hom_adic_valuation_main_theorems (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) (implication_a_b_to_e_2 : matrix_completeness_property)
    {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → index_type_resolution_approximation_system n} {cell : Fin Q.r → Finset ℕ} (hg : 0 < g)
    (hD : system_compatibility g n S₀ Q co cell) {L : Type} [Field L] [CharZero L] {M : extended_curve_data L g n} (hM : M.period_matrix_structure S₀)
    (homogeneous_submodule_as_span : Q.bounded_orbit_point (M.indicator_map ∘ co)) {L' : Type} [Field L'] (ρ : L →+* L') {S : Finset ℕ} {b : Fin (2 * g) → L'}
    {D : extended_curve_data L' g n} (h : (M.map ρ).valid_transition S b D) :
    ∃ D' : extended_curve_data L g n, (∃ S' b', M.valid_transition S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, h_rewrite_3, -⟩ := cells.height_with_iff.ring_span_char L g M.tostep_function_structure_matrix_step_filtration_foundations hM.1.1
  have h_bound_78 : (M.map ρ).period_matrix_structure S₀ :=
    ⟨⟨(h_rewrite_3 L' ρ).1, fun j w hw => by show ρ (M.c j w) = 0; rw [hM.1.2.1 j w hw, map_zero],
      (h_rewrite_3 L' ρ).2.2.1 hM.1.2.2.1, hM.1.2.2.2⟩, ((implication_a_b_to_e_2 L g n M hg hM.2).2.2.2.2.2.2 L' ρ).1⟩
  have h_etale_chart_2 : D.good_hypotheses := h.2.1
  have h_valuation_bound_4 : D.cardinality_delta_norm_bounds = S := h.1.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨h_valuation_bound_4 ▸ h_etale_chart_2.1.card, fun i hi => h_etale_chart_2.1.range i (h_valuation_bound_4 ▸ hi)⟩
  have hz : (S', D.indicator_map ∘ co) ∈ Q.triple_from_pair ((M.map ρ).indicator_map ∘ co) :=
    (hD.triple_from_pair L' (M.map ρ) h_bound_78 (S', D.indicator_map ∘ co)).2
      ⟨b, D, show (M.map ρ).valid_transition (cell S') b D by rw [hS']; exact h, rfl⟩
  rw [map_coeff_composition] at hz
  obtain ⟨z', hz', z_decomposition⟩ := homogeneous_submodule_as_span L' ρ _ hz
  obtain ⟨b', D', h_solution_exists, co_intertwining⟩ := (hD.triple_from_pair L M hM z').1 hz'
  refine ⟨D', ⟨_, b', h_solution_exists⟩, ?_⟩
  obtain ⟨-, -, -, -, -, h_map_rho_eq, -⟩ := cells.height_with_iff.ring_span_char L g D'.tostep_function_structure_matrix_step_filtration_foundations h_solution_exists.2.1.1
  have h1 : S' = z'.1 := congrArg Prod.fst z_decomposition
  have h2 : D.indicator_map ∘ co = ρ ∘ z'.2 := congrArg Prod.snd z_decomposition
  refine module_eq_of_data_agreement cells embedding_structure_valuation_independence_properties hg h_etale_chart_2 ((implication_a_b_to_e_2 L g n D' hg h_solution_exists.2.1).2.2.2.2.2.2 L' ρ).1 h.1.2.1
    ((h_map_rho_eq L' ρ).2.2.1 h_solution_exists.1.2.1) ?_ ?_
  · show D.cardinality_delta_norm_bounds = D'.cardinality_delta_norm_bounds
    rw [h_valuation_bound_4, ← hS', h1]
    exact h_solution_exists.1.1.2.2.1.symm
  · refine range_cover_propagation hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← co_intertwining] at this
    rw [map_coeff_composition]
    exact this

theorem implication_a_b_e_to_n : implication_main_hypotheses_to_descent_valuation := by
  intro main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties implication_a_b_to_e_2 g n S₀ Q co cell hg hD L _ _
  have cells := main_hypothesis_bundle_assembled.cells
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.height_with_iff.ring_span_char
  refine ⟨fun M hM => ⟨?_, ?_, ?_⟩, fun M M' hM hM' hN hN' hr_intro co_intertwining => ?_,
    fun O D S h_remainder_11 h_etale_chart_2 hDN hr_intro co_intertwining => ?_⟩
  · have hx := (hD.point L (M.indicator_map ∘ co)).2 ⟨M, hM, rfl⟩
    have hdisc := hD.discr L M Q.base hs hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
    show _ ↔ M.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : L)
    rw [nonvanishing_field_char hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T h_mul_le_19 intro_hyp_3
    have h_p_divides := range_cover_propagation (P := fun p => M.indicator_map p ∈ T) hD.box.1 intro_hyp_3
    have cubic_diophantine_bound_for_helper_fn := (cells.height_with_iff.generate L T g M.tostep_function_structure_matrix_step_filtration_foundations hg h_mul_le_19 hM.1.1).2 hM.1.2.2.1
      fun p hp => h_p_divides _ (left_injection_in_target_set hp)
    have complex_sign_to_zmod2 : ∀ i j, M.val i j ∈ T := fun i =>
      ((embedding_structure_valuation_independence_properties L g M.tostep_function_structure_matrix_step_filtration_foundations hM.1.1).2 (M.val i) (hM.2.2 i)).2.2.2.1 T cubic_diophantine_bound_for_helper_fn fun j hj => h_p_divides _ (right_injection_in_target_set i hj)
    obtain ⟨C₀, frame_derivative_formula, is_unit_preserved_under_ring_map, hN, hE⟩ :=
      (hbl L g M.tostep_function_structure_matrix_step_filtration_foundations hM.1.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, cubic_diophantine_bound_for_helper_fn j w⟩, rfl⟩
    let M₀ : extended_curve_data T g n := ⟨C₀, fun i j => ⟨M.val i j, complex_sign_to_zmod2 i j⟩⟩
    have h_module_eq_2 : M₀.map T.subtype = M := module_eq_of_tower_val is_unit_preserved_under_ring_map rfl
    refine ⟨M₀, ⟨⟨frame_derivative_formula, hE hM.1.2.1, hN hM.1.2.2.1, ?_⟩, frame_derivative_formula, fun i => system_solution_ring_hom_reflect (ρ := T.subtype) Subtype.val_injective ?_⟩, h_module_eq_2⟩
    · rw [← hM.1.2.2.2, ← is_unit_preserved_under_ring_map]
      rfl
    · rw [is_unit_preserved_under_ring_map]
      exact hM.2.2 i
  · intro homogeneous_submodule_as_span
    have hfin := matrix_relation_targets_finite cells embedding_structure_valuation_independence_properties hg hs hM.2
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, h_solution_exists⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, h_solution_exists.1.1.2.2.1 ▸ h_solution_exists⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := relation_lifts_along_ring_hom_adic_valuation_main_theorems cells embedding_structure_valuation_independence_properties implication_a_b_to_e_2 hg hD hM homogeneous_submodule_as_span ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact module_eq_of_data_agreement cells embedding_structure_valuation_independence_properties hg hM hM' hN hN' hr_intro
      (range_cover_propagation hD.box.1 fun i => congrFun co_intertwining i)
  · have h_p_divides := range_cover_propagation (P := fun p => D.indicator_map p ∈ O) hD.box.1 co_intertwining
    have cubic_diophantine_bound_for_helper_fn := (cells.height_with_iff.generate L O.toSubring g D.tostep_function_structure_matrix_step_filtration_foundations hg h_remainder_11 h_etale_chart_2.1).2 hDN
      fun p hp => h_p_divides _ (left_injection_in_target_set hp)
    have complex_sign_to_zmod2 : ∀ i j, D.val i j ∈ O := fun i =>
      ((embedding_structure_valuation_independence_properties L g D.tostep_function_structure_matrix_step_filtration_foundations h_etale_chart_2.1).2 (D.val i) (h_etale_chart_2.2 i)).2.2.2.1 O.toSubring cubic_diophantine_bound_for_helper_fn
        fun j hj => h_p_divides _ (right_injection_in_target_set i hj)
    obtain ⟨D₀, frame_derivative_formula, is_unit_preserved_under_ring_map, hN, -⟩ :=
      (hbl L g D.tostep_function_structure_matrix_step_filtration_foundations h_etale_chart_2.1).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, cubic_diophantine_bound_for_helper_fn j w⟩, rfl⟩
    let D₁ : extended_curve_data O g n := ⟨D₀, fun i j => ⟨D.val i j, complex_sign_to_zmod2 i j⟩⟩
    have h_map_eq_p : D₁.map O.subtype = D := module_eq_of_tower_val is_unit_preserved_under_ring_map rfl
    have hv₁ : D₁.good_hypotheses := ⟨frame_derivative_formula, fun i => system_solution_ring_hom_reflect (ρ := O.subtype) Subtype.val_injective (by rw [is_unit_preserved_under_ring_map]; exact h_etale_chart_2.2 i)⟩
    refine ⟨D₁, hv₁, h_map_eq_p, ?_⟩
    have h_40 : D₁.cardinality_delta_norm_bounds = cell S := by rw [← hr_intro, ← is_unit_preserved_under_ring_map]; rfl
    show _ ↔ D₁.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => (1 : O)
    rw [nonvanishing_local_ring_char (hD.discr O D₁ S h_remainder_11 hv₁ (hN hDN) h_40)]
    refine exists_congr fun l => ?_
    rw [← h_map_eq_p, map_coeff_composition, Function.comp_assoc, aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings, ValuationSubring.valuation_eq_one_iff]
    rfl

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

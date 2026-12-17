import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace main_result_107

open Polynomial IntermediateField

def lifted_polynomial {F : Type} [Field F] (σ : F →+* ℂ) : Set ℂ :=
  {z | ∀ p : F[X], p.eval₂ σ z = 0 → p = 0}

theorem transcendental_locus_measurable {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) :
    MeasurableSet (lifted_polynomial σ) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable F[X] := Polynomial.toFinsupp_injective.countable
  have h : (lifted_polynomial σ)ᶜ = ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    ext z
    simp only [lifted_polynomial, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
      IsRoot.def, eval_map]
    constructor
    · rintro ⟨p, hp, kernel_nonzero⟩
      exact ⟨⟨p, kernel_nonzero⟩, hp⟩
    · rintro ⟨⟨p, kernel_nonzero⟩, hp⟩
      exact ⟨p, hp, kernel_nonzero⟩
  rw [← compl_compl (lifted_polynomial σ), h]
  refine MeasurableSet.compl (Set.Countable.measurableSet ?_)
  refine Set.countable_iUnion fun p => (Polynomial.finite_setOfPred_isRoot ?_).countable
  exact (Polynomial.map_ne_zero_iff σ.injective).2 p.2

theorem transcendental_element_maps_to_transcendental_locus {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ}
    (χ : padic_norm_bounds K σ) {t : K} (ht : Transcendental F t) : χ.1 t ∈ lifted_polynomial σ := by
  intro p hp
  by_contra kernel_nonzero
  apply ht
  refine ⟨p, kernel_nonzero, ?_⟩
  have h : χ.1 (aeval t p) = p.eval₂ σ (χ.1 t) := by
    rw [aeval_def, hom_eval₂, χ.2]
  rw [hp] at h
  exact (injective_iff_map_eq_zero χ.1).1 χ.1.injective _ h

theorem embedding_determined_by_generators {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {t y : K}
    (h_bound_101 : IntermediateField.adjoin F {t, y} = ⊤) {χ χ' : padic_norm_bounds K σ}
    (ht : χ.1 t = χ'.1 t) (hy : χ.1 y = χ'.1 y) : χ = χ' := by
  let S : IntermediateField F K := (RingHom.eqLocusField χ.1 χ'.1).toIntermediateField
    fun x => by
      show χ.1 (algebraMap F K x) = χ'.1 (algebraMap F K x)
      rw [← RingHom.comp_apply, χ.2, ← RingHom.comp_apply, χ'.2]
  have hS : IntermediateField.adjoin F {t, y} ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ht
    · exact hy
  apply Subtype.ext
  ext x
  have hx : x ∈ S := hS (h_bound_101 ▸ IntermediateField.mem_top)
  exact hx

theorem local_deriv_bound (hB : tower_solution) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : purely_transcendental F K) (σ : F →+* ℂ) {t y u s d vanishing_on_invertible_R_matrices combine_tori : K} (ht : Transcendental F t)
    (h_bound_101 : IntermediateField.adjoin F {t, y} = ⊤) (hd : d ≠ 0)
    (hu : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (hy : KaehlerDifferential.D F K y = vanishing_on_invertible_R_matrices • KaehlerDifferential.D F K t)
    (hs : KaehlerDifferential.D F K s = combine_tori • KaehlerDifferential.D F K t)
    (χ₀ : padic_norm_bounds K σ) :
    ∃ (U V : Set ℂ) (successor_x triple_y_one_one_y_inv fs : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧
      ContinuousOn successor_x U ∧ DifferentiableOn ℂ triple_y_one_one_y_inv U ∧ ContinuousOn fs U ∧ Set.InjOn triple_y_one_one_y_inv U ∧
      (∀ χ : padic_norm_bounds K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 y = successor_x (χ.1 t) ∧
        χ.1 u = triple_y_one_one_y_inv (χ.1 t) ∧ χ.1 d = deriv triple_y_one_one_y_inv (χ.1 t) ∧ χ.1 s = fs (χ.1 t)) ∧
      ∀ z ∈ U, z ∈ lifted_polynomial σ → ∃ χ : padic_norm_bounds K σ, χ.1 t = z ∧ χ.1 y ∈ V := by
  obtain ⟨independent_set_extension_defect_element, eval_subst_valuation, f1, extension_defect, hV1, height_eq_one_when_in_ring, hy1, hf1, h1, e1⟩ := hB F K hK σ t y y vanishing_on_invertible_R_matrices χ₀ ht h_bound_101 hy
  obtain ⟨derivation_integrality, gl_lift_valuation_cover, f2, threshold_bound_indexing_construction, hV2, height_of_pair_u_one, hy2, hf2, h2, -⟩ := hB F K hK σ t y u d χ₀ ht h_bound_101 hu
  obtain ⟨valuation_integrality_bounds_2, valid_configuration_valuation, parametric_hypotheses_imply_cardinality_bound, h_cubic, hV3, max_coefficient_norm, h_recursion_snd, degree_bound_result, h3, -⟩ := hB F K hK σ t y s combine_tori χ₀ ht h_bound_101 hs
  have moller_character_formula : deriv f2 (χ₀.1 t) ≠ 0 := by
    rw [← (h2 χ₀ height_of_pair_u_one hy2).2]
    exact (map_ne_zero_iff _ χ₀.1.injective).2 hd
  have hstrict := (hf2.analyticAt (threshold_bound_indexing_construction.mem_nhds height_of_pair_u_one)).hasStrictDerivAt
  obtain ⟨W, h_irreducible_dim3, h_is_open_w, h_tendsto_3⟩ := mem_nhds_iff.1 (hstrict.eventually_left_inverse moller_character_formula)
  have hV : IsOpen (eval_subst_valuation ∩ gl_lift_valuation_cover ∩ valid_configuration_valuation) := (hV1.inter hV2).inter hV3
  have hUo : IsOpen (independent_set_extension_defect_element ∩ f1 ⁻¹' (eval_subst_valuation ∩ gl_lift_valuation_cover ∩ valid_configuration_valuation) ∩ derivation_integrality ∩ valuation_integrality_bounds_2 ∩ W) :=
    (((hf1.continuousOn.isOpen_inter_preimage extension_defect hV).inter threshold_bound_indexing_construction).inter h_cubic).inter h_is_open_w
  have h_f1_eval_eq : f1 (χ₀.1 t) = χ₀.1 y := (h1 χ₀ height_eq_one_when_in_ring hy1).1.symm
  refine ⟨independent_set_extension_defect_element ∩ f1 ⁻¹' (eval_subst_valuation ∩ gl_lift_valuation_cover ∩ valid_configuration_valuation) ∩ derivation_integrality ∩ valuation_integrality_bounds_2 ∩ W, eval_subst_valuation ∩ gl_lift_valuation_cover ∩ valid_configuration_valuation, f1, f2, parametric_hypotheses_imply_cardinality_bound, hUo, hV,
    ⟨⟨⟨⟨height_eq_one_when_in_ring, ?_⟩, height_of_pair_u_one⟩, max_coefficient_norm⟩, h_tendsto_3⟩, ⟨⟨hy1, hy2⟩, h_recursion_snd⟩,
    hf1.continuousOn.mono fun z hz => hz.1.1.1.1, hf2.mono fun z hz => hz.1.1.2,
    degree_bound_result.continuousOn.mono fun z hz => hz.1.2, ?_, ?_, ?_⟩
  · show f1 (χ₀.1 t) ∈ eval_subst_valuation ∩ gl_lift_valuation_cover ∩ valid_configuration_valuation
    rw [h_f1_eval_eq]
    exact ⟨⟨hy1, hy2⟩, h_recursion_snd⟩
  · intro a ha b hb hab
    have hA : hstrict.localInverse f2 _ _ moller_character_formula (f2 a) = a := h_irreducible_dim3 ha.2
    have hB' : hstrict.localInverse f2 _ _ moller_character_formula (f2 b) = b := h_irreducible_dim3 hb.2
    rw [← hA, hab, hB']
  · intro χ h_chi_ne_zero h_chi_zero
    exact ⟨(h1 χ h_chi_ne_zero.1.1.1.1 h_chi_zero.1.1).1, (h2 χ h_chi_ne_zero.1.1.2 h_chi_zero.1.2).1,
      (h2 χ h_chi_ne_zero.1.1.2 h_chi_zero.1.2).2, (h3 χ h_chi_ne_zero.1.2 h_chi_zero.2).1⟩
  · intro z hz hg
    obtain ⟨χ, h_chi_ne_zero, h_chi_zero⟩ := e1 z hz.1.1.1.1 hg
    refine ⟨χ, h_chi_ne_zero, ?_⟩
    have : χ.1 y = f1 z := by
      rw [← h_chi_ne_zero]
      exact (h1 χ (h_chi_ne_zero ▸ hz.1.1.1.1) h_chi_zero).1
    rw [this]
    exact hz.1.1.1.2

end main_result_107

theorem main_result_107 : algebraic_independence_implies_parametrization := by
  intro G hB F K _ _ _ _ hK σ t u s d ht hd hu
  classical
  obtain ⟨hfin, -, hbij⟩ := G.conjecture_main_props F K hK.1
  have := hfin t ht
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F (IntermediateField.adjoin F {t})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin F {t}) K
  have h_bound_101 : IntermediateField.adjoin F {t, y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple, hy, IntermediateField.restrictScalars_top]
  have hsep := hbij t ⟨ht, inferInstance⟩
  obtain ⟨vanishing_on_invertible_R_matrices, hdy⟩ := hsep.2 (KaehlerDifferential.D F K y)
  obtain ⟨combine_tori, hds⟩ := hsep.2 (KaehlerDifferential.D F K s)
  choose U V successor_x triple_y_one_one_y_inv fs hUo hVo htU hyV hfy hfu bilinear_form_sub_left hinj complex_sign_to_zmod2 hex using
    fun χ₀ => main_result_107.local_deriv_bound hB hK σ ht h_bound_101 hd hu hdy.symm hds.symm χ₀
  by_cases hE : IsEmpty (padic_norm_bounds K σ)
  · refine ⟨fun _ => ∅, fun _ => id, fun _ => id, fun _ => id,
      { toFun := fun χ => hE.elim χ, invFun := fun x => (Set.notMem_empty _ x.2.2).elim,
        left_inv := fun χ => hE.elim χ, right_inv := fun x => (Set.notMem_empty _ x.2.2).elim },
      fun n => ⟨MeasurableSet.empty, Set.injOn_empty _, continuousOn_empty _,
        continuousOn_empty _, fun z hz => (Set.notMem_empty _ hz).elim⟩, fun χ => hE.elim χ⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨T, h_continuous_4, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun χ₀ => U χ₀ ×ˢ V χ₀)
    fun χ₀ => (hUo χ₀).prod (hVo χ₀)
  have hcov : ∀ χ : padic_norm_bounds K σ, ∃ χ₀ ∈ T, χ.1 t ∈ U χ₀ ∧ χ.1 y ∈ V χ₀ := by
    intro χ
    have h : (χ.1 t, χ.1 y) ∈ ⋃ χ₀, U χ₀ ×ˢ V χ₀ := Set.mem_iUnion.2 ⟨χ, htU χ, hyV χ⟩
    rw [← hTU] at h
    obtain ⟨i, h_mem_subring, hi⟩ := Set.mem_iUnion₂.1 h
    exact ⟨i, h_mem_subring, hi.1, hi.2⟩
  have type_nonempty : T.Nonempty := by
    obtain ⟨χ⟩ := hE
    obtain ⟨χ₀, h, -⟩ := hcov χ
    exact ⟨χ₀, h⟩
  obtain ⟨g, hg⟩ := h_continuous_4.exists_eq_range type_nonempty
  have hcov' : ∀ χ : padic_norm_bounds K σ, ∃ n, χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := by
    intro χ
    obtain ⟨χ₀, hT, h⟩ := hcov χ
    rw [hg] at hT
    obtain ⟨n, rfl⟩ := hT
    exact ⟨n, h⟩
  let M : ℕ → Set ℂ := fun n => {z | z ∈ U (g n) ∧ z ∈ main_result_107.lifted_polynomial σ ∧
    ∀ k < n, ¬ (z ∈ U (g k) ∧ successor_x (g n) z ∈ V (g k))}
  have hmem : ∀ χ : padic_norm_bounds K σ, χ.1 t ∈ M (Nat.find (hcov' χ)) := by
    intro χ
    have sp := Nat.find_spec (hcov' χ)
    refine ⟨sp.1, main_result_107.transcendental_element_maps_to_transcendental_locus χ ht,
      fun k hk h => Nat.find_min (hcov' χ) hk ⟨h.1, ?_⟩⟩
    rw [(complex_sign_to_zmod2 _ χ sp.1 sp.2).1]
    exact h.2
  let e : padic_norm_bounds K σ ≃ Σ n, M n :=
    { toFun := fun χ => ⟨Nat.find (hcov' χ), χ.1 t, hmem χ⟩
      invFun := fun x => Classical.choose (hex (g x.1) x.2.1 x.2.2.1 x.2.2.2.1)
      left_inv := by
        intro χ
        have sp := Nat.find_spec (hcov' χ)
        have hc := Classical.choose_spec
          (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)
        refine main_result_107.embedding_determined_by_generators h_bound_101 hc.1 ?_
        have ht' : (Classical.choose
            (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)).1 t ∈
            U (g (Nat.find (hcov' χ))) := by
          rw [hc.1]
          exact sp.1
        rw [(complex_sign_to_zmod2 _ _ ht' hc.2).1, hc.1, ← (complex_sign_to_zmod2 _ χ sp.1 sp.2).1]
      right_inv := by
        rintro ⟨n, z, hz⟩
        have hc := Classical.choose_spec (hex (g n) z hz.1 hz.2.1)
        set χ := Classical.choose (hex (g n) z hz.1 hz.2.1)
        have hP : χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := ⟨by rw [hc.1]; exact hz.1, hc.2⟩
        have first_map_eq : Nat.find (hcov' χ) = n := by
          refine le_antisymm (Nat.find_min' _ hP) ?_
          by_contra hle
          have hlt := not_le.1 hle
          have sp := Nat.find_spec (hcov' χ)
          refine hz.2.2 _ hlt ⟨by rw [← hc.1]; exact sp.1, ?_⟩
          rw [← hc.1, ← (complex_sign_to_zmod2 _ χ hP.1 hP.2).1]
          exact sp.2
        exact Sigma.subtype_ext first_map_eq hc.1 }
  refine ⟨M, fun n => triple_y_one_one_y_inv (g n), fun n => deriv (triple_y_one_one_y_inv (g n)), fun n => fs (g n), e, ?_, ?_⟩
  · intro n
    have hM : M n = U (g n) ∩ main_result_107.lifted_polynomial σ ∩
        ⋂ k, ⋂ (_ : k < n), (U (g n) ∩ U (g k) ∩ successor_x (g n) ⁻¹' V (g k))ᶜ := by
      ext z
      simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun k hk h => c k hk ⟨h.1.2, h.2⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun k hk h => c k hk ⟨⟨a, h.1⟩, h.2⟩⟩⟩
    refine ⟨?_, (hinj (g n)).mono fun z hz => hz.1, (bilinear_form_sub_left (g n)).mono fun z hz => hz.1,
      ((hfu (g n)).deriv (hUo (g n))).continuousOn.mono fun z hz => hz.1,
      fun z hz => ((hfu (g n)).differentiableAt ((hUo (g n)).mem_nhds hz.1)).hasDerivAt⟩
    rw [hM]
    refine ((hUo _).measurableSet.inter (main_result_107.transcendental_locus_measurable σ)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_)
    exact (((hfy _).mono Set.inter_subset_left).isOpen_inter_preimage
      ((hUo _).inter (hUo _)) (hVo _)).measurableSet
  · intro χ
    have sp := Nat.find_spec (hcov' χ)
    exact ⟨rfl, (complex_sign_to_zmod2 _ χ sp.1 sp.2).2⟩

end bounded_height_framework.smooth_proper_integral_curve

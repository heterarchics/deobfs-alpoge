import Proofs.flat_derivation_extension
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

namespace transcendence_degree_frame_rank

open Module IntermediateField Cardinal

theorem trdeg_invariant_under_field_iso {R S A : Type} [Field R] [Field S] [Field A] [Algebra S A]
    (e : R ≃+* S) :
    @Algebra.trdeg R A _ _ ((algebraMap S A).comp e.toRingHom).toAlgebra = Algebra.trdeg S A := by
  let _ : Algebra R A := ((algebraMap S A).comp e.toRingHom).toAlgebra
  have key : ∀ s : Set A,
      AlgebraicIndependent R ((↑) : s → A) ↔ AlgebraicIndependent S ((↑) : s → A) :=
    fun s =>
    (algebraicIndependent_ringHom_iff_of_comp_eq (x := ((↑) : s → A)) e (RingHom.id A)
      Function.injective_id rfl).symm
  apply le_antisymm
  · exact ciSup_le' fun s => ((key s.1).1 s.2).cardinalMk_le_trdeg
  · exact ciSup_le' fun s => ((key s.1).2 s.2).cardinalMk_le_trdeg

theorem trdeg_basis_embedding_exists {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] {ι : Type}
    [Finite ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) (J : Set ι) :
    ∃ ψ : ℂ →+* Ω, (∀ c, algebraMap ℂ Ω c ∈ Set.range ψ) ∧
      (∀ i ∉ J, b i ∈ Set.range ψ) ∧
      @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = #J := by
  classical
  let L : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ (b '' Jᶜ)
  let K : IntermediateField L Ω := algebraicClosure L Ω
  have mem_iff_zero_ht : ∀ x ∈ L, x ∈ K := fun x hx => K.algebraMap_mem (⟨x, hx⟩ : L)
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have hcont : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have sym_implies : #Ω ≤ #ℂ := by
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis' b hb
    have h2 : #ι ≤ #ℂ := (Cardinal.lt_aleph0_of_finite ι).le.trans hcont.le
    calc #Ω ≤ max (max #ℂ #ι) ℵ₀ := h1
      _ = #ℂ := by rw [max_eq_left h2, max_eq_left hcont.le]
  have tsupport_subset_x : #K ≤ #Ω := Cardinal.mk_le_of_injective Subtype.val_injective
  have h_complex_le_k : #ℂ ≤ #K :=
    Cardinal.mk_le_of_injective
      (f := fun c : ℂ => (⟨algebraMap ℂ Ω c, mem_iff_zero_ht _ (L.algebraMap_mem c)⟩ : K))
      fun c c' h => (algebraMap ℂ Ω).injective (congrArg Subtype.val h)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := K) hcont
    (Cardinal.eq.mp (le_antisymm h_complex_le_k (tsupport_subset_x.trans sym_implies)))
  have hrange : ∀ x ∈ K, x ∈ Set.range ((algebraMap K Ω).comp e.toRingHom) := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp⟩
  refine ⟨(algebraMap K Ω).comp e.toRingHom, fun c => hrange _ (mem_iff_zero_ht _ (L.algebraMap_mem c)),
    fun i hi => hrange _ (mem_iff_zero_ht _ (IntermediateField.subset_adjoin ℂ _ ⟨i, hi, rfl⟩)), ?_⟩
  rw [trdeg_invariant_under_field_iso]
  have hKL : Algebra.trdeg K Ω = Algebra.trdeg L Ω := by
    have : FaithfulSMul L K :=
      (faithfulSMul_iff_algebraMap_injective L K).mpr (algebraMap L K).injective
    have : FaithfulSMul K Ω :=
      (faithfulSMul_iff_algebraMap_injective K Ω).mpr (algebraMap K Ω).injective
    have h := trdeg_add_eq L K (A := Ω)
    rwa [trdeg_eq_zero, zero_add] at h
  have h_sum_bound_11 : Algebra.trdeg ℂ L + Algebra.trdeg L Ω = #J + #(Jᶜ : Set ι) := by
    have : FaithfulSMul ℂ L :=
      (faithfulSMul_iff_algebraMap_injective ℂ L).mpr (algebraMap ℂ L).injective
    have : FaithfulSMul L Ω :=
      (faithfulSMul_iff_algebraMap_injective L Ω).mpr (algebraMap L Ω).injective
    rw [trdeg_add_eq ℂ L (A := Ω), ← hb.cardinalMk_eq_trdeg, Cardinal.mk_sum_compl]
  have padic_val_bound : #(Jᶜ : Set ι) ≤ Algebra.trdeg ℂ L := by
    have hi : AlgebraicIndependent ℂ
        (fun i : (Jᶜ : Set ι) =>
          (⟨b i, IntermediateField.subset_adjoin ℂ _ ⟨i, i.2, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val (hb.1.comp _ Subtype.val_injective)
    exact hi.cardinalMk_le_trdeg
  have h_card_sum_2 : #J ≤ Algebra.trdeg L Ω := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl J).mp hb.1).2
    have h' : AlgebraicIndependent L (fun j : J => b j) := by
      open scoped algebraAdjoinAdjoin in
      exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    exact h'.cardinalMk_le_trdeg
  have hfin : #J + #(Jᶜ : Set ι) < ℵ₀ := by
    rw [Cardinal.mk_sum_compl]; exact Cardinal.lt_aleph0_of_finite ι
  obtain ⟨n1, h1⟩ := Cardinal.lt_aleph0.mp ((self_le_add_right _ _).trans_lt (h_sum_bound_11 ▸ hfin))
  obtain ⟨shift_two_2, h2⟩ := Cardinal.lt_aleph0.mp ((self_le_add_left _ _).trans_lt (h_sum_bound_11 ▸ hfin))
  obtain ⟨degree_triple, h3⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite J)
  obtain ⟨square_cubic_bound, h4⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite (Jᶜ : Set ι))
  rw [hKL, h2, h3]
  rw [h1, h2, h3, h4] at h_sum_bound_11
  rw [h1, h4] at padic_val_bound
  rw [h2, h3] at h_card_sum_2
  norm_cast at h_sum_bound_11 padic_val_bound h_card_sum_2 ⊢
  omega

theorem derivations_spanned_by_transcendence_basis (hD : derivation_nondegeneracy) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    [Fintype ι] [DecidableEq ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) :
    ∃ p : ι → Derivation ℤ Ω Ω,
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
        d = ∑ i, d (b i) • p i := by
  have hU := (hD ℂ Ω).1 ι b hb 0
  choose p hp using fun i => (hU (fun j => if j = i then 1 else 0)).exists
  refine ⟨p, fun d hd => ?_⟩
  have h_sum_eq_12 : ∀ x, (∑ i, d (b i) • p i) x = ∑ i, d (b i) * p i x := fun x => by
    change Derivation.coeFnAddMonoidHom (∑ i, d (b i) • p i) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  apply (hU fun j => d (b j)).unique
  · exact ⟨fun c => by simpa using hd c, fun j => rfl⟩
  · refine ⟨fun c => ?_, fun j => ?_⟩
    · rw [h_sum_eq_12]
      simp [(hp _).1 c]
    · rw [h_sum_eq_12]
      simp [(hp _).2 j]

theorem frame_rank_formula_transcendence_degree_frame_rank (hL : conjecture_bundle_reduced_basis_valuation) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F) (hg : 2 ≤ genus_2 Ω F) :
    finrank Ω (X.R 2 0) = 3 * genus_2 Ω F - 3 := by
  have total_coeff_degree : ((2 : ℤ) • X.K + 0 : divisor_data Ω F).degree_2 = 2 * (2 * (genus_2 Ω F : ℤ) - 2) := by
    rw [add_zero, divisor_data.divisor_smul_coeff, hL.rank_formula_3 Ω F X]
  have h := hL.finrank_degree Ω F ((2 : ℤ) • X.K + 0) (by rw [total_coeff_degree]; omega)
  rw [total_coeff_degree] at h
  have h' : (finrank Ω (X.R 2 0) : ℤ) = 3 * genus_2 Ω F - 3 := by
    unfold Frame.R
    rw [h]
    ring
  omega

theorem frame_trdeg_derivation_vanishing (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (hD : derivation_nondegeneracy) {Ω F : Type} [Field Ω]
    [Field F] [Algebra ℂ Ω] [Algebra Ω F] [hc : alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F)
    (hg : 2 ≤ genus_2 Ω F) (s : ℕ) (hs : Algebra.trdeg ℂ Ω = s)
    (frame_derivative_formula : ∀ q ∈ X.R 2 0,
      (∀ (d : Derivation ℤ Ω Ω) a, linear_constraints d → good_element_condition_growth_sequence_moments d a → frame_deriv_sum X a q = 0) → q = 0) :
    ∃ ψ : ℂ →+* Ω, @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = (3 * genus_2 Ω F - 3 : ℕ) ∧
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (ψ c) = 0) → Flat F d → d = 0 := by
  classical
  have : IsAlgClosed Ω := hc.h_alg_closed
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite B := by
    have h := hB.cardinalMk_eq_trdeg
    rw [hs] at h
    exact Cardinal.lt_aleph0_iff_finite.mp (h ▸ Cardinal.natCast_lt_aleph0)
  have : Fintype B := Fintype.ofFinite B
  let b : B → Ω := (↑)
  obtain ⟨p, exp_nilpotent_intertiner⟩ := derivations_spanned_by_transcendence_basis hD hB
  obtain ⟨-, θ, homomorphism_lift_via_surjection, homogeneous_lift_valuation_coefficient_matrix_encoding, -⟩ := hP Ω F X
  let flat_case_split : B → Module.Dual Ω (X.R 2 0) := fun i => θ (p i)
  have h_gaussian_diff : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
      θ d = ∑ i, d (b i) • flat_case_split i := by
    intro d hd
    conv_lhs => rw [exp_nilpotent_intertiner d hd]
    rw [map_sum]
    simp only [map_smul]
    rfl
  let W : Submodule Ω (Module.Dual Ω (X.R 2 0)) := Submodule.span Ω (Set.range flat_case_split)
  have co_intertwining : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    have hq' : ∀ i, flat_case_split i q = 0 := fun i => hq _ (Submodule.subset_span ⟨i, rfl⟩)
    have h0 := frame_derivative_formula q.1 q.2 fun d a hd ha => by
      rw [homomorphism_lift_via_surjection d a ha q, h_gaussian_diff d hd]
      simp [hq']
    exact (Submodule.mem_bot Ω).mpr (Subtype.ext h0)
  have : FiniteDimensional Ω (X.R 2 0) := hL.h_finite_dim_7 Ω F _
  have hW : finrank Ω W = 3 * genus_2 Ω F - 3 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [co_intertwining, finrank_bot, add_zero, frame_rank_formula_transcendence_degree_frame_rank hL X hg] at h
    exact h
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' Ω flat_case_split
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = 3 * genus_2 Ω F - 3 := by
    rw [← hW, ← finrank_span_eq_card hli, h_deformation]
  obtain ⟨ψ, h_psi_prop_6, h_psi_zero, pred_trace⟩ := trdeg_basis_embedding_exists hB (Set.range a)
  refine ⟨ψ, ?_, fun d hd hfl => ?_⟩
  · rw [pred_trace, Cardinal.mk_range_eq a ha, Cardinal.mk_fintype, hcard]
  have hdψ : ∀ x ∈ Set.range ψ, d x = 0 := by
    rintro _ ⟨c, rfl⟩
    exact hd c
  have h_d_map_zero : ∀ c, d (algebraMap ℂ Ω c) = 0 := fun c => hdψ _ (h_psi_prop_6 c)
  have hout : ∀ i ∉ Set.range a, d (b i) = 0 := fun i hi => hdψ _ (h_psi_zero i hi)
  have h_siegel_exists : θ d = 0 := (homogeneous_lift_valuation_coefficient_matrix_encoding d).2 hfl
  have hsum : ∑ k, d (b (a k)) • (flat_case_split ∘ a) k = 0 := by
    rw [← h_siegel_exists, h_gaussian_diff d h_d_map_zero]
    exact Fintype.sum_of_injective a ha _ _ (fun i hi => by simp [hout i hi]) fun k => rfl
  have cubic_diophantine_bound_for_helper_fn : ∀ i, d (b i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      exact Fintype.linearIndependent_iff.mp hli _ hsum k
    · exact hout i hi
  calc d = ∑ i, d (b i) • p i := exp_nilpotent_intertiner d h_d_map_zero
    _ = 0 := by simp only [cubic_diophantine_bound_for_helper_fn, zero_smul, Finset.sum_const_zero]

end transcendence_degree_frame_rank

open transcendence_degree_frame_rank in
theorem placeholder_theorem_result : prop_chain_b_derivation_extension_lattice_reduction := by
  intro hL hP hD _ hV g hg
  obtain ⟨Ω, F, _, _, _, _, _, X, s, hgen, hs, frame_derivative_formula⟩ := hV g hg
  subst hgen
  obtain ⟨ψ, pred_trace, hfl⟩ := frame_trdeg_derivation_vanishing hL hP hD X hg s hs frame_derivative_formula
  exact ⟨Ω, F, _, _, ψ.toAlgebra, _, inferInstance, rfl, pred_trace, hfl⟩

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

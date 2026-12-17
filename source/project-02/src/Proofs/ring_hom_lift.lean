import Proofs.diophantine_approximation_conditions

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.ring_homomorphism_lifting
open reduced_basis_valuation

section
variable {E R₁ R₂ : Type} [Field E] [Field R₁] [Field R₂] [Algebra R₁ E] [Algebra R₂ E]

def hahn_series_algebra_map_eventual_arithmetic_properties (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) : R₁ →+* R₂ where
  toFun a := (h a).choose
  map_one' := (algebraMap R₂ E).injective (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' a b := (algebraMap R₂ E).injective (((h (a * b)).choose_spec).trans ((map_mul _ a b).trans (by
    rw [map_mul, (h a).choose_spec, (h b).choose_spec])))
  map_zero' := (algebraMap R₂ E).injective (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' a b := (algebraMap R₂ E).injective (((h (a + b)).choose_spec).trans ((map_add _ a b).trans (by
    rw [map_add, (h a).choose_spec, (h b).choose_spec])))

theorem lift_ring_hom_commutes (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) (a : R₁) :
    algebraMap R₂ E (hahn_series_algebra_map_eventual_arithmetic_properties h a) = algebraMap R₁ E a := (h a).choose_spec

theorem algebraic_subset_monotone (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map (hahn_series_algebra_map_eventual_arithmetic_properties h), (Polynomial.map_ne_zero_iff (hahn_series_algebra_map_eventual_arithmetic_properties h).injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at he
  have hc : (algebraMap R₂ E).comp (hahn_series_algebra_map_eventual_arithmetic_properties h) = algebraMap R₁ E := RingHom.ext fun a => lift_ring_hom_commutes h a
  rw [hc]
  exact he

theorem transcendental_implies_transcendental_smaller (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : Transcendental R₂ x) : Transcendental R₁ x := fun ha => hx (algebraic_subset_monotone h ha)

end

end ring_homomorphism_lifting

open ring_homomorphism_lifting in
theorem bounded_approximation_to_existence : flat_prop_bounded_approx_implies_main_existence := by
  intro γ τ hτ
  set F := IntermediateField.adjoin ℚ (Set.range γ) with hF
  have hind : AlgebraicIndepOn F id ({τ} : Set ℂ) := algebraicIndependent_unique_type_iff.2 hτ
  obtain ⟨B, h_left_kernel, hB⟩ := exists_isTranscendenceBasis_superset hind
  have tau_in_b : τ ∈ B := h_left_kernel rfl
  set S0 : Set ℂ := ((↑) : B → ℂ) '' {(⟨τ, tau_in_b⟩ : B)}ᶜ with hS0
  have h_sqrt_nonneg_2 : Transcendental (Algebra.adjoin F S0) τ :=
    ((AlgebraicIndependent.iff_transcendental_adjoin_image (⟨τ, tau_in_b⟩ : B)).1 hB.1).2
  have transpose_bound : Transcendental (IntermediateField.adjoin F S0) τ :=
    IntermediateField.transcendental_adjoin_iff.2 h_sqrt_nonneg_2
  set K' : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range γ ∪ S0) with hK'
  have transcendence_rank_bundle : ∀ x ∈ F, x ∈ K' := fun x hx =>
    IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left hx
  have h_subset_adjoin : ∀ x ∈ S0, x ∈ K' := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  have h_mem_adjoin_5 : ∀ x ∈ K', x ∈ IntermediateField.adjoin F S0 := by
    intro x hx
    have : K' ≤ (IntermediateField.adjoin F S0).restrictScalars ℚ := by
      rw [hK', IntermediateField.adjoin_le_iff]
      rintro y (⟨i, rfl⟩ | hy)
      · exact (IntermediateField.adjoin F S0).algebraMap_mem
          (⟨γ i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)
      · exact IntermediateField.subset_adjoin F S0 hy
    exact this hx
  have h_trace_eq_4 : Transcendental K' τ := transcendental_implies_transcendental_smaller (R₂ := IntermediateField.adjoin F S0)
    (fun (a : K') => ⟨⟨(a : ℂ), h_mem_adjoin_5 a a.2⟩, rfl⟩) transpose_bound
  set h_zero_smul := algebraicClosure K' ℂ with l_pos
  have sqrt_eight_lambda_eta_le : Transcendental h_zero_smul τ := fun ha => h_trace_eq_4 (ha.restrictScalars K')
  have h_subset_algebra_map : ∀ x ∈ K', x ∈ h_zero_smul := fun x hx => h_zero_smul.algebraMap_mem (⟨x, hx⟩ : K')
  let L : Subfield ℂ := h_zero_smul.toSubfield
  have hL : ∀ x, x ∈ L ↔ x ∈ h_zero_smul := fun x => Iff.rfl
  have h_is_alg_closed : IsAlgClosed h_zero_smul := (algebraicClosure.isAlgClosure K' ℂ).isAlgClosed
  refine ⟨L, ⟨?_, ?_, inferInstance, ?_, ?_⟩, fun i => (hL _).2 (h_subset_algebra_map _ (transcendence_rank_bundle _
    (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)))⟩
  · exact (RingHom.charZero_iff (algebraMap L ℂ).injective).2 inferInstance
  · exact h_is_alg_closed
  · exact transcendental_implies_transcendental_smaller (R₂ := h_zero_smul) (fun (a : L) => ⟨⟨(a : ℂ), (hL _).1 a.2⟩, rfl⟩) sqrt_eight_lambda_eta_le
  ·
    have halg := hB.isAlgebraic_field
    refine ⟨fun x => algebraic_subset_monotone (R₁ := IntermediateField.adjoin F (Set.range ((↑) : B → ℂ)))
      (fun (a : IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))) => ⟨⟨(a : ℂ), ?_⟩, rfl⟩)
      (halg.isAlgebraic x)⟩
    have hmem : ∀ y ∈ L, y ∈ IntermediateField.adjoin L {τ} := fun y hy =>
      (IntermediateField.adjoin L {τ}).algebraMap_mem (⟨y, hy⟩ : L)
    have hsub : (IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))).toSubfield ≤
        (IntermediateField.adjoin L {τ}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | ⟨b, rfl⟩)
      · exact hmem _ ((hL _).2 (h_subset_algebra_map _ (transcendence_rank_bundle _ c.2)))
      · by_cases hb : (b : ℂ) = τ
        · rw [hb]
          exact IntermediateField.mem_adjoin_simple_self L τ
        · refine hmem _ ((hL _).2 (h_subset_algebra_map _ (h_subset_adjoin _ ⟨b, ?_, rfl⟩)))
          intro hb'
          exact hb (congrArg Subtype.val (Set.mem_singleton_iff.1 hb'))
    exact hsub a.2

end bounded_height_framework.algebraic_independence_bounding

import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace derivation_uniqueness

theorem derivation_unique_by_generator {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (t : L)
    (h : ∀ a : L, ∃ s : L, KaehlerDifferential.D k L a = s • KaehlerDifferential.D k L t)
    (δ δ' : Derivation k L M) (e : δ t = δ' t) : δ = δ' := by
  ext a
  obtain ⟨s, hs⟩ := h a
  rw [← Derivation.liftKaehlerDifferential_comp_D δ a,
    ← Derivation.liftKaehlerDifferential_comp_D δ' a, hs, map_smul, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D, e]

theorem transcendental_element_from_frame {k L : Type} [Field k] [Field L] [Algebra k L] (hL : purely_transcendental k L)
    (d : Derivation k L L) (t : L) (ht : d t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hL.2 t halg
  have h0 := d.map_algebraMap c
  rw [hc, ht] at h0
  exact one_ne_zero h0

theorem derivation_unique_char_zero {k L M : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (hS : conjecture_main_properties) (hL : purely_transcendental k L)
    (d : Derivation k L L) (t : L) (ht : d t = 1) (δ δ' : Derivation k L M)
    (e : δ t = δ' t) : δ = δ' := by
  have pred_trace := transcendental_element_from_frame hL d t ht
  obtain ⟨hfin, -, hbij⟩ := hS k L hL.1
  have := hfin t pred_trace
  have hsep : transcendental_separable_field_extension_valuation k t := ⟨pred_trace, inferInstance⟩
  refine derivation_unique_by_generator t (fun a => ?_) δ δ' e
  obtain ⟨s, hs⟩ := (hbij t hsep).2 (KaehlerDifferential.D k L a)
  exact ⟨s, hs.symm⟩

end derivation_uniqueness

theorem derivation_uniqueness : lattice_axioms_implies_hyperfilter_extension := by
  intro hL hS F E K₀ K₁ _ _ _ _ _ _ _ _ _ i t d₀ d₁ hF₀ hF₁ hi hadj ht₀ ht₁
  let _ : Algebra E dual_algebraic_closure_Q := (IsAlgClosed.lift (R := ℚ) (S := E) (M := dual_algebraic_closure_Q)).toRingHom.toAlgebra
  let _ : Algebra F dual_algebraic_closure_Q := ((algebraMap E dual_algebraic_closure_Q).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower ℚ E dual_algebraic_closure_Q := IsScalarTower.of_algebraMap_eq fun q => by
    rw [← RingHom.comp_apply, Subsingleton.elim ((algebraMap E dual_algebraic_closure_Q).comp (algebraMap ℚ E))]
  have : Algebra.IsAlgebraic E dual_algebraic_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  obtain ⟨K, _, _, _, _, _, _, hK⟩ := hS.join_field_ranges E K₁ dual_algebraic_closure_Q
  obtain ⟨-, transcendence_rank_bundle, h_valuation_filtration⟩ := hS.pushout_preserves E K₁ dual_algebraic_closure_Q K hF₁ inferInstance hK
  have : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K := ⟨inferInstance, inferInstance, transcendence_rank_bundle.1⟩
  have hx : Transcendental dual_algebraic_closure_Q (algebraMap K₁ K (i t)) :=
    (h_valuation_filtration (i t) (derivation_uniqueness.transcendental_element_from_frame hF₁ d₁ (i t) ht₁)).1
  obtain ⟨D, hD⟩ := hL.exists_derivation_unit dual_algebraic_closure_Q K (algebraMap K₁ K (i t))
    (fun c hc => hx (hc ▸ isAlgebraic_algebraMap c))
  let _ : Algebra K₀ K := ((algebraMap K₁ K).comp i).toAlgebra
  let _ : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  have h1 : IsScalarTower F K₀ K := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap E K (algebraMap F E a) = algebraMap K₁ K (i (algebraMap F K₀ a))
    rw [hi]
    exact IsScalarTower.algebraMap_apply E K₁ K _
  have h2 : IsScalarTower F dual_algebraic_closure_Q K := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap E K (algebraMap F E a) =
      algebraMap dual_algebraic_closure_Q K (algebraMap E dual_algebraic_closure_Q (algebraMap F E a))
    exact IsScalarTower.algebraMap_apply E dual_algebraic_closure_Q K _
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, h1, h2, inferInstance, inferInstance,
    inferInstance, ⟨algebraMap K₁ K (i t), D, hD⟩, fun a => rfl, fun a => rfl, ?_, rfl, ?_,
    ?_⟩
  · rw [eq_top_iff, ← hK, adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ adjoin E (Set.range i) := hadj ▸ mem_top
    have hle : adjoin E (Set.range i) ≤
        ((adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K))).restrictScalars E).comap
          (IsScalarTower.toAlgHom E K₁ K) := by
      rw [adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact subset_adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) ⟨a, rfl⟩
    exact hle hy
  · intro a
    have h := derivation_uniqueness.derivation_unique_char_zero hS.separating_polynomial_def hF₀ d₀ t ht₀
      ((D.restrictScalars F).compAlgebraMap K₀)
      ((Algebra.linearMap K₀ K).compDer d₀) (by
        show D (algebraMap K₁ K (i t)) = algebraMap K₀ K (d₀ t)
        rw [hD, ht₀, map_one])
    exact DFunLike.congr_fun h a
  · intro a
    have h := derivation_uniqueness.derivation_unique_char_zero hS.separating_polynomial_def hF₁ d₁ (i t) ht₁
      ((D.restrictScalars E).compAlgebraMap K₁)
      ((Algebra.linearMap K₁ K).compDer d₁) (by
        show D (algebraMap K₁ K (i t)) = algebraMap K₁ K (d₁ (i t))
        rw [hD, ht₁, map_one])
    exact DFunLike.congr_fun h a

end bounded_height_framework.scheme_height_bounds.Scheme

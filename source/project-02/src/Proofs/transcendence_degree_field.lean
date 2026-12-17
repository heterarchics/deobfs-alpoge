import Proofs.transcendental_degree_conjectures

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable.transcendence_degree_field_constructions

open IntermediateField

theorem transcendence_degree_one_for_alg_closed_char_zero (k F : Type) [Field k] [Field F] [Algebra k F] [h : alg_closed_char_zero_with_transcendental_ext k F] :
    Algebra.trdeg k F = 1 := by
  obtain ⟨x, hx, hfin⟩ := h.finite_type_integral_finitely_generated
  have hind : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have hb : IsTranscendenceBasis k (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, Set.range_const]
    exact Algebra.IsAlgebraic.of_finite _ _
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem field_iso_preserves_algebraic_structure {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [h : alg_closed_char_zero_with_transcendental_ext Ω F]
    (i : Ω →+* Ω) (j : F →+* F) (hj : Function.Surjective j)
    (hc : ∀ a, j (algebraMap Ω F a) = algebraMap Ω F (i a)) : compatible_field_extension i j := by
  refine ⟨hc, ?_, ?_⟩
  · rw [hj.range_eq, IntermediateField.adjoin_univ]
  · obtain ⟨x, hx, -⟩ := h.finite_type_integral_finitely_generated
    obtain ⟨y, rfl⟩ := hj x
    exact ⟨y, hx⟩

theorem is_algebraic_of_le {K W : Type} [Field K] [Field W] [Algebra K W]
    {E E' : IntermediateField K W} (h : E ≤ E') {x : W} (hx : IsAlgebraic E x) :
    IsAlgebraic E' x := by
  let _ : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' W := .of_algebraMap_eq fun _ => rfl
  exact hx.extendScalars (IntermediateField.inclusion h).toRingHom.injective

theorem is_algebraic_map_preservation {K W W' : Type} [Field K] [Field W] [Field W'] [Algebra K W] [Algebra K W']
    (e : W →+* W') {E : IntermediateField K W} {E' : IntermediateField K W'}
    (hE : ∀ x ∈ E, e x ∈ E') {w : W} (hw : IsAlgebraic E w) : IsAlgebraic E' (e w) := by
  obtain ⟨p, hp, h_submodule_pow_le⟩ := hw
  let ψ : E →+* E' := (e.comp (algebraMap E W)).codRestrict E' fun x => hE x x.2
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hp, ?_⟩
  have hc : (algebraMap E' W').comp ψ = e.comp (algebraMap E W) := by ext; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, h_submodule_pow_le, map_zero]

theorem adjoin_preimage_eq_top_transcendence_degree_field_constructions {K W : Type} [Field K] [Field W] [Algebra K W] (S : Set W) :
    adjoin K (((↑) : adjoin K S → W) ⁻¹' S) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  have hm : y ∈ (adjoin K (((↑) : adjoin K S → W) ⁻¹' S)).map (adjoin K S).val := by
    have hs : (adjoin K S).val '' (((↑) : adjoin K S → W) ⁻¹' S) = S := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, subset_adjoin K S hx⟩, hx, rfl⟩
    rwa [IntermediateField.adjoin_map, hs]
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).mp hm
  rwa [show z = ⟨y, hy⟩ from Subtype.ext hzy] at hz

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable.transcendence_degree_field_constructions

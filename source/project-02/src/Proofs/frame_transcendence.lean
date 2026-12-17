import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module bounded_height_framework.reduced_basis_valuation IntermediateField

namespace frame_element_transcendence

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem frame_gen_not_algebra_map (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem frame_element_transcendental_transcendental_trace_bound [IsAlgClosed Ω] (X : Frame Ω F) : Transcendental Ω X.x := fun h => by
  have := isAlgebraic_adjoin_simple h.isIntegral
  obtain ⟨c, hc⟩ := adjoin_simple_eq_bot_iff.1 (eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮X.x⟯)
  exact frame_gen_not_algebra_map X c hc.symm

theorem alg_hom_maps_into_submodule {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K] (x : F)
    (a : Ω⟮x⟯) : algebraMap F K a ∈ Ω⟮algebraMap F K x⟯ := by
  have h : (Ω⟮x⟯).map (IsScalarTower.toAlgHom Ω F K) = Ω⟮algebraMap F K x⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  exact h ▸ (mem_map _).2 ⟨a, a.2, rfl⟩

theorem adjoin_is_algebraic_in_K {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K]
    [Algebra.IsAlgebraic F K] (x : F) [FiniteDimensional Ω⟮x⟯ F] :
    Algebra.IsAlgebraic Ω⟮algebraMap F K x⟯ K := by
  have := Algebra.IsAlgebraic.trans Ω⟮x⟯ F K
  let φ : Ω⟮x⟯ →+* Ω⟮algebraMap F K x⟯ :=
    (algebraMap Ω⟮x⟯ K).codRestrict Ω⟮algebraMap F K x⟯ (alg_hom_maps_into_submodule x)
  refine ⟨fun z => ?_⟩
  simpa using (Algebra.IsAlgebraic.isAlgebraic (R := Ω⟮x⟯) z).ringHom_of_comp_eq φ (RingHom.id K)
    φ.injective (by ext; rfl)

end frame_element_transcendence

open frame_element_transcendence in
theorem extended_scheme_implies_algebraic_closure_rank_extended_scheme_cofinal_bounds_2 : extended_scheme_implies_algebraic_closure_rank_extended_scheme_cofinal_bounds_3 := by
  intro k L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE
  have : IsAlgClosed Ω := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := Ω) (F := F)
  have : CharZero Ω := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨hfin, -⟩ := k.def_X.derivation_negativity_degree Ω F E.X.x (frame_gen_not_algebra_map E.X)
  refine ⟨⟨inferInstance, inferInstance, inferInstance,
    (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 (frame_element_transcendental_transcendental_trace_bound E.X),
    adjoin_is_algebraic_in_K E.X.x⟩, finrank_pos, ?_⟩
  obtain ⟨A, hA, -⟩ := k.def_X.unique_derivation_ext F (AlgebraicClosure F) E.a
  obtain ⟨A', hA', -⟩ := k.def_X.unique_derivation_ext F (AlgebraicClosure F) (E.X.D.restrictScalars ℤ)
  obtain ⟨d, moller_column_decomposition, tower_degree_lower_bound, hlift⟩ := hE.lift
  have hA' : ∀ f, A' (algebraMap F _ f) = algebraMap F _ (E.X.D f) := hA'
  refine ⟨A, A', ⟨fun c => ?_, ?_, fun c => ?_, ?_⟩, fun f => ⟨hA f, hA' f⟩⟩
  · rw [card_le_pow_self, IsScalarTower.algebraMap_apply Ω F, hA, hlift, tower_degree_lower_bound, map_zero, map_zero]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA, hlift, moller_column_decomposition, map_one, map_one]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA', Derivation.map_algebraMap, map_zero]
  · rw [hA', E.X.hD, map_one]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

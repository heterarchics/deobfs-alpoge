import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace coprod_desc_closed_immersion

open CategoryTheory Limits AlgebraicGeometry Topology

lemma f_in_valuation_set (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) :
    t ∈ convex_closure R t := by
  show t ∈ integralClosure (Algebra.adjoin R {t}) K
  rw [mem_integralClosure_iff]
  have : algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ = t := rfl
  rw [← this]
  exact isIntegral_algebraMap

lemma coprod_desc_morphism_property {P : MorphismProperty Scheme.{0}} [IsZariskiLocalAtSource P]
    {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) (hf : P f) (hg : P g) :
    P (coprod.desc f g) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) (coprodOpenCover.{_, 0} X Y)]
  rintro (⟨⟩ | ⟨⟩)
  · simpa [coprodOpenCover] using hf
  · simpa [coprodOpenCover] using hg

lemma coprod_desc_comp_coprod_mk {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ⇑(coprod.desc f g) ∘ ⇑(coprodMk X Y) = Sum.elim ⇑f ⇑g := by
  funext x
  rcases x with x | x
  · simp [← Scheme.Hom.comp_apply]
  · simp [← Scheme.Hom.comp_apply]

lemma coprod_desc_range {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Set.range (coprod.desc f g) = Set.range f ∪ Set.range g := by
  rw [← Set.Sum.elim_range, ← coprod_desc_comp_coprod_mk, Set.range_comp,
    (coprodMk X Y).surjective.range_eq, Set.image_univ]

lemma coprod_desc_is_closed_immersion {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : ∀ x y, f x ≠ g y) :
    IsClosedImmersion (coprod.desc f g) := by
  have hs : SurjectiveOnStalks (coprod.desc f g) := coprod_desc_morphism_property f g inferInstance inferInstance
  rw [isClosedImmersion_iff]
  refine ⟨hs, ?_⟩
  have he : IsClosedEmbedding (Sum.elim ⇑f ⇑g) :=
    f.isClosedEmbedding.sumElim g.isClosedEmbedding
      (Sum.elim_injective.mpr ⟨f.isClosedEmbedding.injective, g.isClosedEmbedding.injective, h⟩)
  rw [← coprod_desc_comp_coprod_mk] at he
  have := he.comp (coprodMk X Y).symm.isClosedEmbedding
  simpa [Function.comp_assoc] using this

lemma spec_surjective_range_characterization {A B : Type} [CommRing A] [CommRing B] {X : Scheme.{0}} (f : A →+* B)
    (hf : Function.Surjective f) (c : Spec (.of A) ⟶ X) (y : X) :
    y ∈ Set.range (spec f ≫ c) ↔ ∃ p : PrimeSpectrum A, RingHom.ker f ≤ p.asIdeal ∧ y = c p := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨PrimeSpectrum.comap f x, ?_, rfl⟩
    intro a ha
    show f a ∈ x.asIdeal
    rw [RingHom.mem_ker.mp ha]
    exact zero_mem _
  · rintro ⟨p, hp, rfl⟩
    have : p ∈ Set.range (PrimeSpectrum.comap f) := by
      rw [range_comap_of_surjective _ _ hf]
      exact hp
    obtain ⟨x, hx⟩ := this
    refine ⟨show Spec (.of B) from x, ?_⟩
    rw [Scheme.Hom.comp_apply, ← hx]
    rfl

lemma valuation_map_distinct_points {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : affine_line_cover_data R φ)
    (hφ : φ ≠ 0) (p : PrimeSpectrum (convex_closure R φ⁻¹)) (index_three : convex_closure R φ⁻¹) (corollary_Q : index_three.1 = φ⁻¹)
    (hp : index_three ∈ p.asIdeal) (x : Spec (.of (convex_closure R φ))) : G.a x ≠ G.b p := by
  intro hx
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := G.a) (g := G.b) x
    (show Spec (.of (convex_closure R φ⁻¹)) from p) hx
  have h2 : (spec (Subalgebra.inclusion (le_sup_right (a := convex_closure R φ))).toRingHom)
      (G.meet.isoPullback.inv w) = p := by
    rw [← hw, ← Scheme.Hom.comp_apply, G.meet.isoPullback_inv_snd]
  rw [← h2] at hp
  change Subalgebra.inclusion (le_sup_right (a := convex_closure R φ)) index_three ∈
    (G.meet.isoPullback.inv w : PrimeSpectrum _).asIdeal at hp
  have hunit : IsUnit (Subalgebra.inclusion (le_sup_right (a := convex_closure R φ)) index_three) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨φ, le_sup_left (b := convex_closure R φ⁻¹) (f_in_valuation_set R φ)⟩, ?_⟩
    apply Subtype.ext
    simp [corollary_Q, hφ]
  exact (G.meet.isoPullback.inv w : PrimeSpectrum _).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hp hunit)

end coprod_desc_closed_immersion

open CategoryTheory Limits AlgebraicGeometry Topology in
theorem coprod_desc_closed_immersion : implies_conclusion_c := by
  intro hb R K _ _ _ φ G J s hφ hfin het hs
  have : IsSeparated G.t := hb.cover_base_sep_val R K φ G
  have := G.is_open_immersion_2
  have := G.is_open_immersion
  let z₁ : Spec (.of (convex_closure R φ ⧸ J)) ⟶ G.X := spec (Ideal.Quotient.mk J) ≫ G.a
  let z₂ : Spec (.of R) ⟶ G.X := spec s.toRingHom ≫ G.b
  have h₁ : z₁ ≫ G.t = spec (algebraMap R (convex_closure R φ ⧸ J)) := by
    simp only [z₁, Category.assoc, G.commuting_matrix_entry_bound_lie_lattice_entry_bounds, spec, ← Spec.map_comp]
    rfl
  have h₂ : z₂ ≫ G.t = 𝟙 _ := by
    simp only [z₂, Category.assoc, G.b_factors_through_t, spec, ← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    ext r
    exact s.commutes r
  have : IsFinite (z₁ ≫ G.t) := by
    rw [h₁, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr hfin
  have : UniversallyClosed z₁ := UniversallyClosed.of_comp_of_isSeparated z₁ G.t
  have : IsIso (z₂ ≫ G.t) := by rw [h₂]; infer_instance
  have : UniversallyClosed z₂ := UniversallyClosed.of_comp_of_isSeparated z₂ G.t
  have : IsClosedImmersion (spec s.toRingHom) :=
    IsClosedImmersion.spec_of_surjective _ (fun r => ⟨algebraMap R _ r, s.commutes r⟩)
  have : IsClosedImmersion (spec (Ideal.Quotient.mk J)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsPreimmersion z₁ := by dsimp only [z₁]; infer_instance
  have : IsClosedImmersion z₁ := .of_isPreimmersion z₁ z₁.isClosedMap.isClosed_range
  have : IsClosedImmersion z₂ := .of_isPreimmersion z₂ z₂.isClosedMap.isClosed_range
  let index_three : convex_closure R φ⁻¹ := ⟨φ⁻¹, coprod_desc_closed_immersion.f_in_valuation_set R φ⁻¹⟩
  refine ⟨_, coprod.desc z₁ z₂, ?_, ?_, ?_⟩
  · refine coprod_desc_closed_immersion.coprod_desc_is_closed_immersion z₁ z₂ fun x y hxy => ?_
    refine coprod_desc_closed_immersion.valuation_map_distinct_points G hφ (spec s.toRingHom y) index_three rfl ?_ _ hxy
    show s index_three ∈ y.asIdeal
    rw [hs index_three rfl]
    exact zero_mem _
  · rw [coprod.desc_comp]
    have : IsZariskiLocalAtSource @Etale.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    refine coprod_desc_closed_immersion.coprod_desc_morphism_property (P := @Etale) _ _ ?_ ?_
    · show Etale (z₁ ≫ G.t)
      rw [h₁]
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het)
    · show Etale (z₂ ≫ G.t)
      rw [h₂]
      infer_instance
  · intro y
    rw [coprod_desc_closed_immersion.coprod_desc_range, Set.mem_union,
      coprod_desc_closed_immersion.spec_surjective_range_characterization _ Ideal.Quotient.mk_surjective,
      coprod_desc_closed_immersion.spec_surjective_range_characterization _ (fun r => ⟨algebraMap R _ r, s.commutes r⟩), Ideal.mk_ker]
    rfl

end bounded_height_framework.smooth_proper_integral_curve

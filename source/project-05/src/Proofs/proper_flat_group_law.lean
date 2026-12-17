import Proofs.open_immersion_fraction_field
import Proofs.proper_smooth_model

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι : Type} {c : chart_data_matrix_quadratic_forms A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

structure proper_flat_cover_structure (c : chart_data_matrix_quadratic_forms A.X ι) (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left) :
    Prop where
  proper : IsProper G.hom
  flat : Flat G.hom
  lifted_polynomial : IsPullback j A.X.hom G.hom (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)
  points : ∀ (F : Type) [Field F] (i : K →+* F) (R : Subring F) [IsLocalRing R]
    (P : points_over_algebra A i), (∀ a ∈ O, i a ∈ R) →
    ((∃ Q : Spec (.of R) ⟶ G.left, spec_map_of_ring_hom_galois_scheme_definitions R.subtype ≫ Q = P.to_left_component ≫ j) ↔
      ∃ x, c.lifts_to_affine P.to_left_component x ∧ is_denominator R x 1)
  torsor_construction : ∀ y : G.left, ∃ (U : G.left.Opens) (k : ι) (φ : MvPolynomial ι O →+* Γ(G.left, U)),
    y ∈ U ∧
    IsAffineOpen U ∧ Function.Surjective φ ∧ j ⁻¹ᵁ U = c.domain k ∧
      ∀ (F : Type) [Field F] (i : K →+* F) (P : points_over_algebra A i) x,
      c.lifts_to_affine P.to_left_component x → x k = 1 → ∀ p,
        eval_rational_function (P.to_left_component ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p

open MonObj in
def group_law_compatibility_def (j : A.X.left ⟶ G.left) (d : G ⊗ G ⟶ G) : Prop :=
  ∀ {T : Over (Spec (.of K))} (P Q : T ⟶ A.X)
  (s : T.left ⟶ (G ⊗ G).left), s ≫ (fst G G).left = P.left ≫ j → s ≫ (snd G G).left = Q.left ≫ j →
    s ≫ d.left = (P / Q).left ≫ j

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι : Type} {c : chart_data_matrix_quadratic_forms A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

private theorem lift_derivation_to_base {X T Y : Scheme.{0}} [IsReduced T] [Y.IsSeparated] (t : X ⟶ T)
    [IsDominant t]
    [IsOpenImmersion t] (f : X ⟶ Y) (h : ∀ y ∉ Set.range t, ∃ (U : T.Opens) (g : U.toScheme ⟶ Y),
      y ∈ U ∧
      pullback.fst U.ι t ≫ g = pullback.snd U.ι t ≫ f) : ∃ d : T ⟶ Y, t ≫ d = f := by
  have open_immersion_cover (y : T) : ∃ (Z : Scheme.{0}) (u : Z ⟶ T) (_ : IsOpenImmersion u) (g : Z ⟶ Y),
    y ∈ Set.range u ∧
      ∀ {W : Scheme.{0}} (a : W ⟶ Z) (b : W ⟶ X), a ≫ u = b ≫ t → a ≫ g = b ≫ f := by
    by_cases hy : y ∈ Set.range t
    · exact ⟨X, t, ‹_›, f, hy, fun a b e => by rw [(cancel_mono t).1 e]⟩
    · obtain ⟨U, g, mem, e⟩ := h y hy
      refine ⟨U, U.ι, inferInstance, g, ⟨⟨y, mem⟩, rfl⟩, fun a b w => ?_⟩
      rw [← pullback.lift_fst a b w, Category.assoc, e, pullback.lift_snd_assoc]
  choose Z u _ g mem agree using open_immersion_cover
  let C : T.OpenCover := Scheme.Cover.mkOfCovers T Z u fun y => ⟨y, mem y⟩
  obtain ⟨d, glue⟩ : ∃ d : T ⟶ Y, ∀ y, u y ≫ d = g y := ⟨_, C.ι_glueMorphisms g fun (y y' : T) => by
    change pullback.fst (u y) (u y') ≫ g y = pullback.snd (u y) (u y') ≫ g y'
    have := isReduced_of_isOpenImmersion (pullback.fst (u y) (u y') ≫ u y)
    have : IsDominant (pullback.fst (pullback.fst (u y) (u y') ≫ u y) t) :=
      IsZariskiLocalAtTarget.of_isPullback (IsPullback.of_hasPullback _ _).flip ‹_›
    refine ext_of_isDominant (pullback.fst (pullback.fst (u y) (u y') ≫ u y) t) ?_
    rw [← Category.assoc, ← Category.assoc,
      agree y _ (pullback.snd _ t) ((Category.assoc ..).trans pullback.condition),
      agree y' _ (pullback.snd (pullback.fst (u y) (u y') ≫ u y) t)
        ((Category.assoc ..).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
          pullback.condition))]⟩
  refine ⟨d, Scheme.Cover.hom_ext (C.pullback₁ t) _ _ fun (y : T) => ?_⟩
  change pullback.fst t (u y) ≫ t ≫ _ = pullback.fst t (u y) ≫ f
  rw [pullback.condition_assoc, glue, agree y _ _ pullback.condition.symm]

private theorem tensor_square_geometrically_integral (A : proper_integral_group_obj K) :
    GeometricallyIntegral (A.X ⊗ A.X).hom := by
  refine ⟨fun k _ y Z a b h => ?_⟩
  have : IsIntegral (pullback A.X.hom y) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral k y
  have : IsLocallyNoetherian (pullback A.X.hom y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  have w : (a ≫ pullback.fst A.X.hom A.X.hom) ≫ A.X.hom = b ≫ y := (Category.assoc ..).trans h.w
  have square :
    IsPullback a (pullback.lift _ _ w) (pullback.fst A.X.hom A.X.hom) (pullback.fst A.X.hom y) :=
    .of_bot (by rwa [pullback.lift_snd]) (pullback.lift_fst ..).symm (.of_hasPullback _ _)
  have : GeometricallyIntegral (pullback.lift _ _ w) :=
    MorphismProperty.of_isPullback square inferInstance
  have : Flat (pullback.lift _ _ w) := MorphismProperty.of_isPullback square inferInstance
  have : UniversallyOpen (pullback.lift _ _ w) :=
    MorphismProperty.of_isPullback square inferInstance
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.lift _ _ w)

private theorem pullback_tensor_factorization (h : IsPullback j A.X.hom G.hom (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)) :
    ∃ t : (A.X ⊗ A.X).left ⟶ (G ⊗ G).left, t ≫ (fst G G).left = (fst A.X A.X).left ≫ j ∧
      t ≫ (snd G G).left = (snd A.X A.X).left ≫ j ∧
        IsPullback t (A.X ⊗ A.X).hom (G ⊗ G).hom (spec_map_of_ring_hom_galois_scheme_definitions O.subtype) := by
  have w : (pullback.fst A.X.hom A.X.hom ≫ j) ≫ G.hom = (pullback.snd A.X.hom A.X.hom ≫ j) ≫
    G.hom := by
    rw [Category.assoc, Category.assoc, h.w, pullback.condition_assoc]
  have square :
    IsPullback (pullback.lift _ _ w) (pullback.fst A.X.hom A.X.hom) (pullback.fst G.hom G.hom) j :=
    .of_right (by
      rw [pullback.lift_snd, h.w]
      exact (IsPullback.of_hasPullback _ _).flip.paste_horiz h) (pullback.lift_fst ..)
      (IsPullback.of_hasPullback G.hom G.hom).flip
  exact ⟨pullback.lift _ _ w, pullback.lift_fst .., pullback.lift_snd .., square.paste_vert h⟩

open MonObj in
theorem proper_flat_cover_structure.exists_dvr_compatible_multiplication [IsDiscreteValuationRing O] (h : proper_flat_cover_structure c G j)
    {π : O.toSubring}
    (law : uniform_local_condition c O.toSubring π) : ∃ d, group_law_compatibility_def j d := by
  obtain ⟨t, t₁, t₂, ht⟩ := pullback_tensor_factorization h.lifted_polynomial
  have := h.proper
  have := h.flat
  have := tensor_square_geometrically_integral A
  have : Flat (G ⊗ G).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : LocallyOfFiniteType (G ⊗ G).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : IsIntegral (A.X ⊗ A.X).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A.X ⊗ A.X).hom
  have : G.left.IsSeparated := ⟨by rw [← terminal.comp_from G.hom]; infer_instance⟩
  have := pullback_map_is_open_immersion_matrix_quadratic_forms_3 ht
  obtain ⟨_, _⟩ := pullback_integral_and_dominant ht
  let f : A.X ⊗ A.X ⟶ A.X := fst A.X A.X / snd A.X A.X
  have base : (f.left ≫ j) ≫ G.hom = t ≫ (G ⊗ G).hom := by
    rw [Category.assoc, h.lifted_polynomial.w, Over.w_assoc, ht.w]
  obtain ⟨d, hd⟩ := lift_derivation_to_base t (f.left ≫ j) fun y hy => by
    obtain ⟨F, _, _, _, _, R, _, e, ξ, hR, _, hξ⟩ := stalk_local_ring_factorization_matrix_quadratic_forms_3 ht hy
    have mem (a) (ha : a ∈ O) : algebraMap K F a ∈ R := (SetLike.ext_iff.1 hR a).2 ha
    let P : points_over_algebra A (algebraMap K F) := Additive.ofMul (ξ ≫ fst A.X A.X)
    let Q : points_over_algebra A (algebraMap K F) := Additive.ofMul (ξ ≫ snd A.X A.X)
    obtain ⟨x, hx, nested_aeval_evaluation_map⟩ :=
      (h.points F _ R P mem).1 ⟨Spec.map e.hom ≫ Scheme.fromSpecStalk _ y ≫ (fst G G).left, by
      rw [reassoc_of% hξ, t₁]; exact (Category.assoc ..).symm⟩
    obtain ⟨z, hz, degree_shifted_map⟩ :=
      (h.points F _ R Q mem).1 ⟨Spec.map e.hom ≫ Scheme.fromSpecStalk _ y ≫ (snd G G).left, by
      rw [reassoc_of% hξ, t₂]; exact (Category.assoc ..).symm⟩
    obtain ⟨q, hq⟩ := (h.points F _ R (P - Q) mem).2 ((law F R hR).sub P Q x z hx hz nested_aeval_evaluation_map degree_shifted_map)
    replace hq : spec_map_of_ring_hom_galois_scheme_definitions R.subtype ≫ q = ξ.left ≫ f.left ≫ j := hq.trans (by
      rw [← Category.assoc, ← Over.comp_left, GrpObj.comp_div]; rfl)
    have : IsDominant (spec_map_of_ring_hom_galois_scheme_definitions R.subtype) :=
      ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
      rw [CommRingCat.hom_ofHom,
        (RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective]; exact bot_le)⟩
    have inverse : Spec.map e.hom ≫ Spec.map e.inv = 𝟙 _ := by
      rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id]
    obtain ⟨U, hU, g, hg, -⟩ :=
      spread_out_of_isGermInjective' (G ⊗ G).hom G.hom (x := y) (Spec.map e.inv ≫ q) (by
      rw [← cancel_epi (Spec.map e.hom), Category.assoc, reassoc_of% inverse]
      refine ext_of_isDominant (spec_map_of_ring_hom_galois_scheme_definitions R.subtype) ?_
      rw [reassoc_of% hq, reassoc_of% hξ, ← base, Category.assoc])
    refine ⟨U, g, hU, ?_⟩
    have w : (spec_map_of_ring_hom_galois_scheme_definitions R.subtype ≫ Spec.map e.hom ≫ U.fromSpecStalkOfMem y hU) ≫ U.ι = ξ.left ≫
      t := by
      rw [Category.assoc, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hξ]
    have := isReduced_of_isOpenImmersion (pullback.snd U.ι t)
    have : IsDominant (pullback.lift _ _ w ≫ pullback.snd U.ι t) := by rwa [pullback.lift_snd]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ w) (pullback.snd U.ι t)
    refine ext_of_isDominant (pullback.lift _ _ w) ?_
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc, Category.assoc, ← hg,
      ← hq,
      reassoc_of% inverse]
  refine ⟨Over.homMk d (ext_of_isDominant t (by rw [← Category.assoc, hd, base])),
    fun P Q s hP hQ => ?_⟩
  have hs : s = (lift P Q).left ≫ t := pullback.hom_ext
    (hP.trans (by
      rw [← Over.fst_left, Category.assoc, t₁, ← Category.assoc, ← Over.comp_left, lift_fst]))
    (hQ.trans (by
      rw [← Over.snd_left, Category.assoc, t₂, ← Category.assoc, ← Over.comp_left, lift_snd]))
  change s ≫ d = _
  rw [hs, Category.assoc, hd, ← Category.assoc, ← Over.comp_left, GrpObj.comp_div, lift_fst,
    lift_snd]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι : Type} {c : chart_data_matrix_quadratic_forms A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

open MonObj in
theorem smooth_over_alg_closed_field {F : Type} [Field F] [IsAlgClosed F]
    (X : Over (Spec (.of F))) [GrpObj X]
    [LocallyOfFiniteType X.hom] (h : (X.hom.smoothLocus : Set X.left).Nonempty) : Smooth X.hom := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ, ← not_ne_iff,
    ← Set.nonempty_compl]
  intro H
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints H X.hom.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy : y ∈ X.hom.smoothLocus, hyc⟩ :=
    nonempty_inter_closedPoints h X.hom.smoothLocus.2.isLocallyClosed
  let x' : 𝟙_ _ ⟶ X := Over.homMk _ ((pointEquivClosedPoint X.hom).symm ⟨x, hxc⟩).2
  let y' : 𝟙_ _ ⟶ X := Over.homMk _ ((pointEquivClosedPoint X.hom).symm ⟨y, hyc⟩).2
  let α := (GrpObj.mulRight (A := X) x').symm ≪≫ GrpObj.mulRight (A := X) y'
  have hα : x' ≫ α.hom = y' := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, α]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have ex : x'.left (IsLocalRing.closedPoint F) = x :=
    congrArg Subtype.val ((pointEquivClosedPoint X.hom).apply_symm_apply ⟨x, hxc⟩)
  have eval_mv_poly_map : y'.left (IsLocalRing.closedPoint F) = y :=
    congrArg Subtype.val ((pointEquivClosedPoint X.hom).apply_symm_apply ⟨y, hyc⟩)
  have hα' : α.hom.left x = y := by
    rw [← ex, ← eval_mv_poly_map, ← hα, Over.comp_left]
    exact (Scheme.Hom.comp_apply x'.left α.hom.left _).symm
  have : IsIso α.hom.left := inferInstanceAs (IsIso ((Over.forget _).map α.hom))
  rw! [← hα', ← α.hom.left.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq, Over.w α.hom] at hy
  exact hx hy

theorem smooth_locus_pullback_nonempty {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    [LocallyOfFinitePresentation f]
    [Surjective g] (h : (f.smoothLocus : Set X).Nonempty) :
    ((pullback.snd f g).smoothLocus : Set ↥(pullback f g)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨z, rfl⟩ := (pullback.fst f g).surjective x
  have : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Opens.ι_preimage_self]
  have : Smooth ((pullback.fst f g ⁻¹ᵁ f.smoothLocus).ι ≫ pullback.snd f g) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_morphismRestrict (pullback.fst f g) f.smoothLocus).paste_vert
        (IsPullback.of_hasPullback f g))
      this
  have e := (Scheme.Hom.preimage_smoothLocus_eq (pullback.fst f g ⁻¹ᵁ f.smoothLocus).ι
    (pullback.snd f g)).trans
    (Scheme.Hom.smoothLocus_eq_top _)
  exact ⟨z, e.ge (Set.mem_univ (⟨z, hx⟩ : (pullback.fst f g ⁻¹ᵁ f.smoothLocus : Scheme.Opens _)))⟩

theorem smooth_over_perfect_field_matrix_quadratic_forms_3 {F : Type} [Field F] [PerfectField F] (X : Over (Spec (.of F)))
    [GrpObj X]
    [LocallyOfFiniteType X.hom] [IsReduced X.left] : Smooth X.hom := by
  let g := spec_map_of_ring_hom_galois_scheme_definitions (algebraMap F (AlgebraicClosure F))
  have : Nonempty X.left := ⟨(MonObj.one (X := X)).left (IsLocalRing.closedPoint F)⟩
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := g)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  let : GrpObj (Over.mk X.hom) := inferInstanceAs (GrpObj X)
  let : GrpObj (Over.mk (pullback.snd X.hom g)) := Over.grpObjMkPullbackSnd
  have : LocallyOfFiniteType (Over.mk (pullback.snd X.hom g)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom g))
  exact smooth_over_alg_closed_field (Over.mk (pullback.snd X.hom g))
    (smooth_locus_pullback_nonempty X.hom g X.hom.dense_smoothLocus_of_perfectField.nonempty)

theorem smooth_fiber_to_residue_field_matrix_quadratic_forms_3 {X S : Scheme} (f : X ⟶ S) {F : Type} [Field F]
    (g : Spec (.of F) ⟶ S)
    (h : Smooth (pullback.snd f g)) :
      Smooth (f.fiberToSpecResidueField (g (IsLocalRing.closedPoint F))) := by
  obtain ⟨⟨y, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField F S).symm.surjective g
  have e : (Scheme.SpecToEquivOfField F S).symm ⟨y, φ⟩ (IsLocalRing.closedPoint F) = y :=
    Scheme.fromSpecResidueField_apply y _
  rw [e]
  have : Surjective (Spec.map φ) := ⟨fun _ => ⟨IsLocalRing.closedPoint F, Subsingleton.elim _ _⟩⟩
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (g := Spec.map φ) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  change Smooth (pullback.snd (pullback.snd f (S.fromSpecResidueField y)) (Spec.map φ))
  rw [← pullbackLeftPullbackSndIso_hom_snd]
  have : Smooth (pullback.snd f (Spec.map φ ≫ S.fromSpecResidueField y)) := h
  infer_instance

theorem proper_flat_cover_structure.smooth_over_dvr_perfect_residue [IsDiscreteValuationRing O] [PerfectField (IsLocalRing.ResidueField O)]
    [GrpObj G]
    (h : proper_flat_cover_structure c G j) (witt_vector_algebra_map : IsReduced
      (pullback G.hom (spec_map_of_ring_hom_galois_scheme_definitions (IsLocalRing.residue O)))) :
    Smooth G.hom := by
  have := h.proper
  have := h.flat
  refine Smooth.of_smooth_fiberToSpecResidueField G.hom fun y => ?_
  by_cases hy : y.asIdeal = ⊥
  · have e : y = spec_map_of_ring_hom_galois_scheme_definitions O.subtype (IsLocalRing.closedPoint K) := by
      refine PrimeSpectrum.ext (hy.trans ?_)
      change ⊥ = (IsLocalRing.maximalIdeal K).comap O.subtype
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ O.subtype_injective]
    let : GrpObj (Over.mk A.X.hom) := A.grp
    have := smooth_of_grpObj A.X.hom
    rw [e]
    refine smooth_fiber_to_residue_field_matrix_quadratic_forms_3 G.hom _ ?_
    rw [← h.lifted_polynomial.isoPullback_inv_snd]
    infer_instance
  · have e : y = spec_map_of_ring_hom_galois_scheme_definitions (IsLocalRing.residue O) (IsLocalRing.closedPoint
      (IsLocalRing.ResidueField O)) := by
      refine PrimeSpectrum.ext ((IsLocalRing.eq_maximalIdeal (y.2.isMaximal hy)).trans ?_)
      change _ = (IsLocalRing.maximalIdeal _).comap (IsLocalRing.residue O)
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
    let : GrpObj (Over.mk G.hom) := inferInstanceAs (GrpObj G)
    let : GrpObj (Over.mk (pullback.snd G.hom (spec_map_of_ring_hom_galois_scheme_definitions (IsLocalRing.residue O)))) :=
      Over.grpObjMkPullbackSnd
    have : LocallyOfFiniteType
      (Over.mk (pullback.snd G.hom (spec_map_of_ring_hom_galois_scheme_definitions (IsLocalRing.residue O)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
    have : IsReduced (Over.mk (pullback.snd G.hom (spec_map_of_ring_hom_galois_scheme_definitions (IsLocalRing.residue O)))).left :=
      witt_vector_algebra_map
    rw [e]
    exact smooth_fiber_to_residue_field_matrix_quadratic_forms_3 G.hom _
      (smooth_over_perfect_field_matrix_quadratic_forms_3 (Over.mk (pullback.snd G.hom (spec_map_of_ring_hom_galois_scheme_definitions (IsLocalRing.residue O)))))

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι : Type} {c : chart_data_matrix_quadratic_forms A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

open MonObj in
theorem monoidal_functor_group_transfer {C D : Type*} [Category* C] [Category* D] [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {H : C} {B : D} [GrpObj B]
      (e : B ≅ F.obj H)
    (P : C → Prop) (unit : P (𝟙_ C)) (self : P H) (tensor : ∀ X Y, P X → P Y → P (X ⊗ Y))
    (inj : ∀ T, P T → ∀ a b : T ⟶ H, F.map a = F.map b →
      a = b) {u : 𝟙_ C ⟶ H} (hu : F.map u ≫ e.inv = 1)
    {d : H ⊗ H ⟶ H} (hd : F.map d ≫ e.inv = (F.map (fst H H) ≫ e.inv) / (F.map (snd H H) ≫ e.inv)) :
    ∃ _ : GrpObj H, Nonempty (Grp.mk B ≅ F.mapGrp.obj (Grp.mk H)) := by
  let φ {T : C} (a : T ⟶ H) : F.obj T ⟶ B := F.map a ≫ e.inv
  have comp {S T : C} (s : S ⟶ T) (a : T ⟶ H) : φ (s ≫ a) = F.map s ≫ φ a := by simp [φ]
  have ext {T : C} (hT : P T) {a b : T ⟶ H} (h : φ a = φ b) : a = b :=
    inj T hT a b ((cancel_mono e.inv).1 h)
  have one {T : C} (s : T ⟶ 𝟙_ C) : φ (s ≫ u) = 1 := by
    rw [comp, show φ u = 1 from hu, MonObj.comp_one]
  have div {T : C} (a b : T ⟶ H) : φ (lift a b ≫ d) = φ a / φ b := by
    rw [comp, show φ d = φ (fst H H) / φ (snd H H) from hd, GrpObj.comp_div, ← comp, ← comp,
      lift_fst, lift_snd]
  let i : H ⟶ H := lift (toUnit H ≫ u) (𝟙 H) ≫ d
  have inv {T : C} (a : T ⟶ H) : φ (a ≫ i) = (φ a)⁻¹ := by
    rw [← Category.assoc, comp_lift, div, ← Category.assoc, one, Category.comp_id, one_div]
  let m : H ⊗ H ⟶ H := lift (fst H H) (snd H H ≫ i) ≫ d
  have mul {T : C} (a b : T ⟶ H) : φ (lift a b ≫ m) = φ a * φ b := by
    rw [← Category.assoc, comp_lift, div, lift_fst, lift_snd_assoc, inv, div_inv_eq_mul]
  have mul' {T : C} (s : T ⟶ H ⊗ H) : φ (s ≫ m) = φ (s ≫ fst H H) * φ (s ≫ snd H H) := by
    rw [← mul, lift_comp_fst_snd]
  let grp : GrpObj H :=
    { one := u
      mul := m
      inv := i
      one_mul := ext (tensor _ _ unit self) (by
        rw [mul', whiskerRight_fst, one, _root_.one_mul, whiskerRight_snd, leftUnitor_hom])
      mul_one := ext (tensor _ _ self unit) (by
        rw [mul', whiskerLeft_snd, one, _root_.mul_one, whiskerLeft_fst, rightUnitor_hom])
      mul_assoc := ext (tensor _ _ (tensor _ _ self self) self) (by
        rw [mul', whiskerRight_fst, mul', whiskerRight_snd, ← Category.assoc, mul', Category.assoc,
          Category.assoc,
          whiskerLeft_fst, whiskerLeft_snd, ← Category.assoc _ (snd _ _), mul', _root_.mul_assoc]
        simp)
      left_inv := ext self (by rw [mul, one, ← Category.id_comp i, inv, inv_mul_cancel])
      right_inv := ext self (by rw [mul, one, ← Category.id_comp i, inv, mul_inv_cancel]) }
  refine ⟨grp, ⟨Grp.mkIso e ?_ ?_⟩⟩
  · change η[B] ≫ e.hom = Functor.LaxMonoidal.ε F ≫ F.map u
    rw [(Iso.comp_inv_eq e).1 hu, Hom.one_def, Category.assoc,
      ← Category.assoc (Functor.LaxMonoidal.ε F),
      toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]
  · change μ[B] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ F H H ≫ F.map m
    have := mul' (𝟙 _)
    simp only [Category.id_comp] at this
    rw [(Iso.comp_inv_eq e).1 this, ← Category.assoc, ← Category.assoc, MonObj.comp_mul]
    simp [φ, MonObj.mul_eq_mul]

theorem scheme_theoretically_dominant_cancellation {S W : Scheme} {X Y : Over S} [IsSeparated Y.hom]
    {f g : X ⟶ Y}
    (t : W ⟶ X.left) [IsSchemeTheoreticallyDominant t] (h : t ≫ f.left = t ≫ g.left) : f = g := by
  let t' : Over.mk (t ≫ X.hom) ⟶ X := Over.homMk t
  have e : (equalizer.lift t' (Over.OverMorphism.ext h)).left ≫ (equalizer.ι f g).left = t := by
    rw [← Over.comp_left, equalizer.lift_ι]
    rfl
  have le : (equalizer.ι f g).left.ker ≤ (𝟙 X.left : X.left ⟶ X.left).ker := by
    rw [Scheme.Hom.ker_eq_bot (𝟙 X.left), ← t.ker_eq_bot, ← e]
    exact Scheme.Hom.le_ker_comp _ _
  have s := IsClosedImmersion.lift_fac _ _ le
  ext1
  rw [← Category.id_comp f.left, ← Category.id_comp g.left, ← s, Category.assoc, Category.assoc,
    ← Over.comp_left,
    ← Over.comp_left, equalizer.condition]

theorem valuation_subring_dominant_matrix_quadratic_forms_3 (O : ValuationSubring K) :
    IsSchemeTheoreticallyDominant (spec_map_of_ring_hom_galois_scheme_definitions O.subtype) := by
  have : IsDominant (spec_map_of_ring_hom_galois_scheme_definitions O.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical O.subtype).2
      (((RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective).trans_le bot_le)⟩
  exact .of_isDominant _

open MonObj in
theorem proper_flat_cover_structure.unit_exists_in_ring (h : proper_flat_cover_structure c G j) :
    ∃ u : 𝟙_ (Over (Spec (.of O))) ⟶ G, spec_map_of_ring_hom_galois_scheme_definitions O.subtype ≫ u.left = η[A.X].left ≫ j := by
  have := h.proper
  have ex : ValuativeCriterion.Existence G.hom :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed G.hom) :
      (ValuativeCriterion.Existence ⊓ @QuasiCompact : MorphismProperty Scheme) G.hom).1
  have w : (η[A.X].left ≫ j) ≫ G.hom = spec_map_of_ring_hom_galois_scheme_definitions O.subtype ≫ 𝟙 _ := by
    rw [Category.assoc, h.lifted_polynomial.w, Over.w_assoc]
    simp
  obtain ⟨⟨l, l₁, l₂⟩⟩ := (ex { R := O, K := K, i₁ := η[A.X].left ≫ j, i₂ := 𝟙 _, commSq :=
    ⟨w⟩ }).exists_lift
  exact ⟨Over.homMk l l₂, l₁⟩

open MonObj in
theorem proper_flat_cover_structure.group_structure_from_dvr_multiplication [IsDiscreteValuationRing O] (h : proper_flat_cover_structure c G j) {d : G ⊗ G ⟶ G}
    (hd : group_law_compatibility_def j d) : ∃ _ : GrpObj G,
      Nonempty (Grp.mk A.X ≅ (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)).mapGrp.obj (Grp.mk G)) := by
  have := h.proper
  have := valuation_subring_dominant_matrix_quadratic_forms_3 O
  let e : A.X ≅ (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)).obj G :=
    Over.isoMk h.lifted_polynomial.isoPullback h.lifted_polynomial.isoPullback_hom_snd
  have fac {T : Over (Spec (.of O))} (a : T ⟶ G) :
    ((Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)).map a ≫ e.inv).left ≫ j =
      pullback.fst T.hom (spec_map_of_ring_hom_galois_scheme_definitions O.subtype) ≫ a.left := by
    simp [e, pullback.lift_fst]
  have ext {T : Over (Spec (.of K))} {P Q : T ⟶ A.X} (k : P.left ≫ j = Q.left ≫ j) : P = Q :=
    Over.OverMorphism.ext (h.lifted_polynomial.hom_ext k (P.w.trans Q.w.symm))
  obtain ⟨u, hu⟩ := h.unit_exists_in_ring
  refine monoidal_functor_group_transfer _ e (fun T => Flat T.hom) (inferInstanceAs (Flat (𝟙 _))) h.flat
    (fun X Y _ _ => inferInstanceAs (Flat (pullback.fst X.hom Y.hom ≫ X.hom))) (fun T _ a b k => ?_)
    (u := u) (ext ?_) (d := d) (ext ?_)
  · refine scheme_theoretically_dominant_cancellation (pullback.fst T.hom (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)) ?_
    rw [← fac, ← fac, k]
  · rw [fac, Hom.one_def, Over.comp_left, Category.assoc, ← hu, Over.toUnit_left, ← Category.assoc]
    exact congrArg (· ≫ u.left) ((Category.comp_id _).symm.trans pullback.condition)
  · rw [fac]
    exact hd (T := (Over.pullback (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)).obj (G ⊗ G)) _ _
      (pullback.fst (G ⊗ G).hom (spec_map_of_ring_hom_galois_scheme_definitions O.subtype)) (fac (fst G G)).symm (fac (snd G G)).symm

end matrix_quadratic_forms

end

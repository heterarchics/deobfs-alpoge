import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.algebra_presentation_quotient

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace smooth_pushout_local_factorization

private theorem pushout_postcompose_iso {C : Type w} [Category.{v} C] {Z X Y P Q : C}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} (H : IsPushout f g inl inr) (e : P ≅ Q) :
    IsPushout f g (inl ≫ e.hom) (inr ≫ e.hom) := by
  have t : IsPushout (𝟙 X) inl (inl ≫ e.hom) e.hom := IsPushout.of_horiz_isIso ⟨by simp⟩
  have h := H.paste_horiz t
  simpa using h

private theorem pushout_to_pullback_spec {S R B B' : CommRingCat.{u}} {f : S ⟶ R}
    {f' : S ⟶ B'} {g : R ⟶ B} {g' : B' ⟶ B} (H : IsPushout f f' g g') :
    IsPullback (Spec.map g) (Spec.map g') (Spec.map f) (Spec.map f') :=
  (H.op.map Scheme.Spec).flip

private theorem standard_smooth_implies_smooth_spec {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : RingHom.IsStandardSmooth (CommRingCat.Hom.hom f)) :
    AlgebraicGeometry.Smooth (Spec.map f) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @AlgebraicGeometry.Smooth)).mpr hf.smooth

theorem smooth_local_standard_smooth {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine X] (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom ((V.ι ≫ h).appTop)) := by
  obtain ⟨_, _, V₀, v_bound, h_open, _, _⟩ :=
    AlgebraicGeometry.Smooth.exists_isStandardSmooth h y
  have h_height_bound_26 : V₀ ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have aeval_homogeneous_scaling_span_integrality_transcendence : RingHom.Smooth (CommRingCat.Hom.hom (h.appLE ⊤ V₀ h_height_bound_26)) :=
    AlgebraicGeometry.HasRingHomProperty.appLE (@AlgebraicGeometry.Smooth) h inferInstance
      ⟨⊤, AlgebraicGeometry.isAffineOpen_top X⟩ ⟨V₀, v_bound⟩ h_height_bound_26
  obtain ⟨s, hs, h_log_height_5⟩ :=
    (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
      (RingHom.smooth_iff_locally_isStandardSmooth.mp aeval_homogeneous_scaling_span_integrality_transcendence)
  obtain ⟨t, height_one_spectrum_of_maximal, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ : ∃ t ∈ s, y ∈ Y.basicOpen t := by
    by_contra hcon
    push Not at hcon
    have h2 : Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y h_open)) ''
          (↑s : Set ↑Γ(Y, V₀)))
        ≤ IsLocalRing.maximalIdeal ↑(Y.presheaf.stalk y) := by
      rw [Ideal.span_le]
      rintro z ⟨u, hu, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        (fun h_product_bound_7 => hcon u (Finset.mem_coe.mp hu) ((Y.mem_basicOpen u y h_open).mpr h_product_bound_7))
    have h1 : (1 : ↑(Y.presheaf.stalk y)) ∈
        Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y h_open)) ''
          (↑s : Set ↑Γ(Y, V₀))) := by
      rw [← Ideal.map_span, hs, Ideal.map_top]
      exact Submodule.mem_top
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr (h2 h1))
  have padic_val_bound : Y.basicOpen t ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have h_card_sum_2 : (⊤ : (Y.basicOpen t).toScheme.Opens) ≤ (Y.basicOpen t).ι ⁻¹ᵁ (Y.basicOpen t) := by
    simp
  have : IsLocalization.Away t ↑Γ(Y, Y.basicOpen t) := v_bound.isLocalization_basicOpen t
  have height_one_spectrum := h_log_height_5 t height_one_spectrum_of_maximal ↑Γ(Y, Y.basicOpen t)
  have hA : RingHom.IsStandardSmooth
      (CommRingCat.Hom.hom (h.appLE ⊤ (Y.basicOpen t) padic_val_bound)) := by
    have h0 : h.appLE ⊤ V₀ h_height_bound_26 ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op
        = h.appLE ⊤ (Y.basicOpen t) padic_val_bound :=
      AlgebraicGeometry.Scheme.Hom.appLE_map h h_height_bound_26 (homOfLE (Y.basicOpen_le t)).op
    rw [← h0, CommRingCat.hom_comp]
    exact height_one_spectrum
  refine ⟨Y.basicOpen t, specialization_transfer_preservation_polynomial_evaluation_and_n, v_bound.basicOpen t, ?_⟩
  have hfin : ((Y.basicOpen t).ι ≫ h).appTop
      = h.appLE ⊤ (Y.basicOpen t) padic_val_bound ≫
        (Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ h_card_sum_2 := by
    rw [AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE]
    exact (AlgebraicGeometry.Scheme.Hom.appLE_eq_app ((Y.basicOpen t).ι ≫ h)).symm
  rw [hfin, CommRingCat.hom_comp]
  exact RingHom.isStandardSmooth_respectsIso.1 _
    (asIso ((Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ h_card_sum_2)).commRingCatIsoToRingEquiv hA

theorem surjective_factor_standard_smooth_pushout {S R B : CommRingCat.{u}} (f : S ⟶ R)
    (hf : Function.Surjective ⇑(CommRingCat.Hom.hom f)) (g : R ⟶ B)
    (hg : RingHom.IsStandardSmooth (CommRingCat.Hom.hom g)) :
    ∃ (B' : CommRingCat.{u}) (f' : S ⟶ B') (g' : B' ⟶ B),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom f') ∧
        Function.Surjective ⇑(CommRingCat.Hom.hom g') ∧
        CategoryTheory.IsPushout f f' g g' := by
  let _ : Algebra (↑S : Type u) (↑R : Type u) := (CommRingCat.Hom.hom f).toAlgebra
  let _ : Algebra (↑R : Type u) (↑B : Type u) := (CommRingCat.Hom.hom g).toAlgebra
  let _ : Algebra (↑S : Type u) (↑B : Type u) :=
    ((CommRingCat.Hom.hom g).comp (CommRingCat.Hom.hom f)).toAlgebra
  have : IsScalarTower (↑S : Type u) (↑R : Type u) (↑B : Type u) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsStandardSmooth (↑R : Type u) (↑B : Type u) := hg
  obtain ⟨B', h_rep_exists, stalk_algebra_3, teichmuller_rep_eval, hss, h_teichmuller_cond, e, he⟩ :=
    submersive_presentation_2.standard_smooth_decomposition (↑S : Type u) (↑R : Type u) (↑B : Type u) hf
  have hcoe : ∀ x : (↑R : Type u) ⊗[(↑S : Type u)] B',
      (CommRingCat.Hom.hom (RingEquiv.toCommRingCatIso e.toRingEquiv).hom) x = e x :=
    fun _ => rfl
  have h_extra_78 : ∀ r : (↑R : Type u),
      (algebraMap (↑R : Type u) (↑B : Type u)) r = (CommRingCat.Hom.hom g) r := fun _ => rfl
  have key := pushout_postcompose_iso
    (CommRingCat.isPushout_tensorProduct (↑S : Type u) (↑R : Type u) B')
    (RingEquiv.toCommRingCatIso e.toRingEquiv)
  have e1 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      (↑R : Type u) →+* ((↑R : Type u) ⊗[(↑S : Type u)] B')) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom = g := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun r => ?_
    simpa [hcoe, h_extra_78] using e.commutes r
  have e2 : CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : B' →ₐ[(↑S : Type u)]
        ((↑R : Type u) ⊗[(↑S : Type u)] B')).toRingHom) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom
      = CommRingCat.ofHom teichmuller_rep_eval.toRingHom := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun b => ?_
    simpa [hcoe] using he b
  rw [e1, e2] at key
  exact ⟨CommRingCat.of B', CommRingCat.ofHom (algebraMap (↑S : Type u) B'),
    CommRingCat.ofHom teichmuller_rep_eval.toRingHom, RingHom.isStandardSmooth_algebraMap.mpr ‹_›, h_teichmuller_cond, key⟩

theorem smooth_closed_immersion_local_factorization {X A Y : Scheme.{u}} [AlgebraicGeometry.IsAffine X]
    [AlgebraicGeometry.IsAffine A] (i : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion i]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (A₀ : Scheme.{u})
      (_ : AlgebraicGeometry.IsAffine A₀) (f : A₀ ⟶ A) (_ : AlgebraicGeometry.Smooth f)
      (j : V.toScheme ⟶ A₀) (_ : AlgebraicGeometry.IsClosedImmersion j),
      CategoryTheory.IsPullback j (V.ι ≫ h) f i := by
  obtain ⟨V, hyV, hV, hss⟩ := smooth_local_standard_smooth h y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  obtain ⟨B', f', g', hf', hg', hpo⟩ :=
    surjective_factor_standard_smooth_pushout (i.appTop)
      (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine i).2
      ((V.ι ≫ h).appTop) hss
  have : AlgebraicGeometry.Smooth (Spec.map f') := standard_smooth_implies_smooth_spec f' hf'
  have : AlgebraicGeometry.IsClosedImmersion (Spec.map g') :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hg'
  refine ⟨V, hyV, hV, Spec B', inferInstance, Spec.map f' ≫ A.isoSpec.inv, inferInstance,
    V.toScheme.isoSpec.hom ≫ Spec.map g', inferInstance, ?_⟩
  refine (pushout_to_pullback_spec hpo).flip.of_iso V.toScheme.isoSpec.symm (Iso.refl _)
    X.isoSpec.symm A.isoSpec.symm ?_ ?_ ?_ ?_
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality (V.ι ≫ h)
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality i

theorem pullback_restrict_opens {P B X A : Scheme.{u}} (pb : P ⟶ B) (one_point_to_k : P ⟶ X)
    (b : B ⟶ A) (x : X ⟶ A) (H : CategoryTheory.IsPullback pb one_point_to_k b x) (U : A.Opens)
    (hle : pb ⁻¹ᵁ (b ⁻¹ᵁ U) ≤ one_point_to_k ⁻¹ᵁ (x ⁻¹ᵁ U)) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U))
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict one_point_to_k (x ⁻¹ᵁ U))
      (AlgebraicGeometry.morphismRestrict b U)
      (AlgebraicGeometry.morphismRestrict x U) := by
  have t := _root_.AlgebraicGeometry.isPullback_morphismRestrict x U
  have s := _root_.AlgebraicGeometry.isPullback_morphismRestrict pb (b ⁻¹ᵁ U)
  have s2 := s.paste_vert H
  have p : (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U)) ≫
      (AlgebraicGeometry.morphismRestrict b U) =
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict one_point_to_k (x ⁻¹ᵁ U)) ≫
        (AlgebraicGeometry.morphismRestrict x U) := by
    rw [← cancel_mono U.ι]
    simp [AlgebraicGeometry.morphismRestrict_ι, H.w]
  refine IsPullback.of_bot ?_ p t
  have e1 : (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict one_point_to_k (x ⁻¹ᵁ U)) ≫ (x ⁻¹ᵁ U).ι
      = (pb ⁻¹ᵁ (b ⁻¹ᵁ U)).ι ≫ one_point_to_k := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  have e2 : (AlgebraicGeometry.morphismRestrict b U) ≫ U.ι = (b ⁻¹ᵁ U).ι ≫ b :=
    AlgebraicGeometry.morphismRestrict_ι b U
  rw [e1, e2]
  exact s2

end smooth_pushout_local_factorization

theorem affine_smooth_closed_immersion_local_structure :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) [AlgebraicGeometry.IsAffine X]
      (ideal_comap_inl : X ⟶ Spec (CommRingCat.of k)) (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
      (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth analytic_apply_shift]
      [AlgebraicGeometry.LocallyOfFiniteType analytic_apply_shift]
      (eval_ring_hom_transcendence_valuation_bounds_2 : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion eval_ring_hom_transcendence_valuation_bounds_2],
      eval_ring_hom_transcendence_valuation_bounds_2 ≫ analytic_apply_shift = ideal_comap_inl →
      ∀ (Y : Scheme.{u}) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) (φ : Y ⟶ X)
        [AlgebraicGeometry.Smooth φ], φ ≫ ideal_comap_inl = indexed_family_pullback_along_sigma → ∀ y : ↥Y,
        ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (g : Γ(A, ⊤))
          (_ : (φ ≫ eval_ring_hom_transcendence_valuation_bounds_2).base y ∈ A.basicOpen g) (B : Scheme.{u})
          (_ : AlgebraicGeometry.IsAffine B) (pB : B ⟶ Spec (CommRingCat.of k))
          (_ : AlgebraicGeometry.Smooth pB) (_ : AlgebraicGeometry.LocallyOfFiniteType pB)
          (q : B ⟶ (A.basicOpen g).toScheme) (_ : AlgebraicGeometry.Smooth q)
          (_ : ∀ a : ↥((A.basicOpen g).toScheme), ∃ b : ↥B, q.base b = a)
          (_ : q ≫ (A.basicOpen g).ι ≫ analytic_apply_shift = pB)
          (evaluation_tuple_selector : V.toScheme ⟶ B) (_ : AlgebraicGeometry.IsClosedImmersion evaluation_tuple_selector)
          (ψ : V.toScheme ⟶ (eval_ring_hom_transcendence_valuation_bounds_2 ⁻¹ᵁ A.basicOpen g).toScheme),
          ψ ≫ (eval_ring_hom_transcendence_valuation_bounds_2 ⁻¹ᵁ A.basicOpen g).ι = V.ι ≫ φ ∧
            CategoryTheory.IsPullback evaluation_tuple_selector ψ q
              (AlgebraicGeometry.morphismRestrict eval_ring_hom_transcendence_valuation_bounds_2 (A.basicOpen g)) := by
  intro k _ X _ ideal_comap_inl A _ analytic_apply_shift _ _ eval_ring_hom_transcendence_valuation_bounds_2 _ _ Y indexed_family_pullback_along_sigma φ _ _ y
  obtain ⟨V, hyV, hV, A₀, hA₀, spec_inclusion_localization, hfA, j, hj, Hsq⟩ :=
    smooth_pushout_local_factorization.smooth_closed_immersion_local_factorization eval_ring_hom_transcendence_valuation_bounds_2 φ y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  have : AlgebraicGeometry.IsAffine A₀ := hA₀
  have : AlgebraicGeometry.Smooth spec_inclusion_localization := hfA
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  have h_im_le_flatness : spec_inclusion_localization.base (j.base ⟨y, hyV⟩) = (φ ≫ eval_ring_hom_transcendence_valuation_bounds_2).base y := by
    have hw : (j ≫ spec_inclusion_localization).base ⟨y, hyV⟩ = ((V.ι ≫ φ) ≫ eval_ring_hom_transcendence_valuation_bounds_2).base ⟨y, hyV⟩ := by rw [Hsq.w]
    exact hw
  have hmem : (φ ≫ eval_ring_hom_transcendence_valuation_bounds_2).base y ∈ Set.range spec_inclusion_localization.base := ⟨j.base ⟨y, hyV⟩, h_im_le_flatness⟩
  obtain ⟨pullback_cone_from_matrix, ⟨isomorphism_property_O, ⟨g, rfl⟩, rfl⟩, hpU, h_mem_set_5⟩ :=
    (AlgebraicGeometry.isBasis_basicOpen A).exists_subset_of_mem_open hmem
      spec_inclusion_localization.isOpenMap.isOpen_range
  have hle : j ⁻¹ᵁ (spec_inclusion_localization ⁻¹ᵁ A.basicOpen g) ≤ (V.ι ≫ φ) ⁻¹ᵁ (eval_ring_hom_transcendence_valuation_bounds_2 ⁻¹ᵁ A.basicOpen g) := by
    have q_exists : (j ≫ spec_inclusion_localization) ⁻¹ᵁ A.basicOpen g = ((V.ι ≫ φ) ≫ eval_ring_hom_transcendence_valuation_bounds_2) ⁻¹ᵁ A.basicOpen g := by
      rw [Hsq.w]
    exact le_of_eq q_exists
  have pullback_restrict := smooth_pushout_local_factorization.pullback_restrict_opens j (V.ι ≫ φ) spec_inclusion_localization eval_ring_hom_transcendence_valuation_bounds_2 Hsq
    (A.basicOpen g) hle
  have h_is_affine_open : AlgebraicGeometry.IsAffineOpen (spec_inclusion_localization ⁻¹ᵁ A.basicOpen g) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top A₀).basicOpen _
  have : AlgebraicGeometry.IsAffine (spec_inclusion_localization ⁻¹ᵁ A.basicOpen g).toScheme := h_is_affine_open
  have affine_open_image : AlgebraicGeometry.IsAffineOpen (j ⁻¹ᵁ (spec_inclusion_localization ⁻¹ᵁ A.basicOpen g)) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen, AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top V.toScheme).basicOpen _
  have : AlgebraicGeometry.IsAffine (j ⁻¹ᵁ (spec_inclusion_localization ⁻¹ᵁ A.basicOpen g)).toScheme := affine_open_image
  set W : V.toScheme.Opens := j ⁻¹ᵁ (spec_inclusion_localization ⁻¹ᵁ A.basicOpen g)
  have hrange : Set.range (W.ι ≫ V.ι).base = Set.range ((W.ι ≫ V.ι).opensRange).ι.base := by
    simp
  obtain ⟨e, h_scheme_iso⟩ : ∃ e : W.toScheme ≅ ((W.ι ≫ V.ι).opensRange).toScheme,
      e.hom ≫ ((W.ι ≫ V.ι).opensRange).ι = W.ι ≫ V.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (W.ι ≫ V.ι) _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h1 : e.inv ≫ (W.ι ≫ V.ι) = ((W.ι ≫ V.ι).opensRange).ι := by
    rw [Iso.inv_comp_eq]
    exact h_scheme_iso.symm
  have h_v_exists_2 : AlgebraicGeometry.IsAffineOpen ((W.ι ≫ V.ι).opensRange) :=
    AlgebraicGeometry.isAffineOpen_opensRange (W.ι ≫ V.ι)
  have h_main_13 : y ∈ (W.ι ≫ V.ι).opensRange := by
    show y ∈ Set.range (W.ι ≫ V.ι).base
    refine ⟨⟨⟨y, hyV⟩, ?_⟩, rfl⟩
    show spec_inclusion_localization.base (j.base ⟨y, hyV⟩) ∈ A.basicOpen g
    rw [h_im_le_flatness]
    exact hpU
  have h_basic_open_prop : ∀ a : ↥((A.basicOpen g).toScheme),
      ∃ b : ↥((spec_inclusion_localization ⁻¹ᵁ A.basicOpen g).toScheme),
        (AlgebraicGeometry.morphismRestrict spec_inclusion_localization (A.basicOpen g)).base b = a := by
    intro a
    obtain ⟨x, hx⟩ := h_mem_set_5 a.2
    have vec_in_lifted_ideal : x ∈ spec_inclusion_localization ⁻¹ᵁ A.basicOpen g := by
      show spec_inclusion_localization.base x ∈ A.basicOpen g
      rw [hx]
      exact a.2
    refine ⟨⟨x, vec_in_lifted_ideal⟩, Subtype.ext ?_⟩
    have hb := AlgebraicGeometry.morphismRestrict_base_coe spec_inclusion_localization (A.basicOpen g)
      (⟨x, vec_in_lifted_ideal⟩ : ↥(spec_inclusion_localization ⁻¹ᵁ A.basicOpen g))
    exact hb.trans hx
  have hψ' : V.toScheme.homOfLE hle ≫
      (AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (eval_ring_hom_transcendence_valuation_bounds_2 ⁻¹ᵁ A.basicOpen g) ≫
        (eval_ring_hom_transcendence_valuation_bounds_2 ⁻¹ᵁ A.basicOpen g).ι) = W.ι ≫ V.ι ≫ φ := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  refine ⟨(W.ι ≫ V.ι).opensRange, h_main_13, h_v_exists_2, g, hpU, (spec_inclusion_localization ⁻¹ᵁ A.basicOpen g).toScheme,
    inferInstance,
    (AlgebraicGeometry.morphismRestrict spec_inclusion_localization (A.basicOpen g)) ≫ (A.basicOpen g).ι ≫ analytic_apply_shift,
    inferInstance, inferInstance,
    AlgebraicGeometry.morphismRestrict spec_inclusion_localization (A.basicOpen g), inferInstance, h_basic_open_prop, rfl,
    e.inv ≫ AlgebraicGeometry.morphismRestrict j (spec_inclusion_localization ⁻¹ᵁ A.basicOpen g), inferInstance,
    e.inv ≫ (V.toScheme.homOfLE hle ≫
      AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (eval_ring_hom_transcendence_valuation_bounds_2 ⁻¹ᵁ A.basicOpen g)), ?_, ?_⟩
  · rw [← h1]
    simp only [Category.assoc]
    rw [hψ']
  · refine pullback_restrict.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp

end ideal_sheaf_smooth_resolution

end

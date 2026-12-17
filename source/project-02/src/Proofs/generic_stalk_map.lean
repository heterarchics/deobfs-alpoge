import Proofs.hermite_norm_curve_props

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties



namespace stalk_map_generic_point_factorization

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial IntermediateField smooth_proper_integral_curve

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

def card_le_pow_self (x : C.X) : F →+* C.X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial).hom

lemma stalk_map_algebra_map_compat (x : C.X) (c : F) :
    algebraMap (C.X.presheaf.stalk x) C.field (card_le_pow_self C x c) =
      algebraMap F C.field c := by
  have h : ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial) ≫
      C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes trivial) =
      (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫
        C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
    simp only [Category.assoc]
    congr 2
    exact TopCat.Presheaf.germ_stalkSpecializes _ _ _
  exact congrArg (fun f => f.hom c) h

lemma generic_stalk_algebra_map_id (a : C.X.presheaf.stalk (genericPoint C.X)) :
    @algebraMap _ C.field _ _ (stalkFunctionFieldAlgebra C.X (genericPoint C.X)) a = a := by
  change (C.X.presheaf.stalkSpecializes _).hom a = a
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma spec_map_germ_factorization (x : C.X) (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) :
    ((Spec.map φ ≫ C.X.fromSpecStalk x) ≫ C.hom).appTop =
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial ≫ φ ≫ (Scheme.ΓSpecIso _).inv := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  have : (Spec (C.X.presheaf.stalk x)).presheaf.map (homOfLE (le_top (a := ⊤))).op = 𝟙 _ := by
    rw [← (Spec (C.X.presheaf.stalk x)).presheaf.map_id]; rfl
  simp only [Category.assoc]
  rw [Scheme.ΓSpecIso_inv_naturality, this, Category.id_comp]

lemma over_iff_pullback_eq (σ : F →+* ℂ) (x : C.X)
    (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) :
    (Spec.map φ ≫ C.X.fromSpecStalk x) ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ↔
      φ.hom.comp (card_le_pow_self C x) = σ := by
  have graded_eigenvector_fixed : (Spec.map (CommRingCat.ofHom σ)).appTop =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom σ ≫ (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  constructor
  · intro h
    have h2 := congrArg (fun f => f.appTop) h
    simp only [spec_map_germ_factorization, graded_eigenvector_fixed] at h2
    ext c
    have h3 := congrArg (fun f => ((Scheme.ΓSpecIso (.of F)).inv ≫ f ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom).hom c) h2
    simpa [card_le_pow_self] using h3
  · intro h
    apply ext_of_isAffine
    rw [spec_map_germ_factorization, graded_eigenvector_fixed]
    rw [← h]
    have e : CommRingCat.ofHom (φ.hom.comp (card_le_pow_self C x)) =
        (Scheme.ΓSpecIso (.of F)).inv ≫
        C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial ≫ φ := by
      ext c; rfl
    rw [e]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma transcendental_implies_generic_point (g : large_curve_properties_bundle) [NumberField F] (σ : F →+* ℂ) (x : C.X)
    (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) [IsLocalHom φ.hom]
    (hσ : φ.hom.comp (card_le_pow_self C x) = σ) (t : C.field) (T : ℂ)
    (hT : ∀ p : F[X], p.eval₂ σ T = 0 → p = 0)
    (a : C.X.presheaf.stalk x) (ha : algebraMap _ C.field a = t) (h_26 : φ a = T) :
    x = genericPoint C.X := by
  have hunit : ∀ p : F[X], p ≠ 0 → IsUnit (p.eval₂ (card_le_pow_self C x) a) := by
    intro p hp
    apply isUnit_of_map_unit φ.hom
    rw [Polynomial.hom_eval₂, hσ, h_26]
    exact IsUnit.mk0 _ (fun h => hp (hT p h))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : F[X], algebraMap _ C.field (p.eval₂ (card_le_pow_self C x) a) = aeval t p := by
    intro p
    rw [Polynomial.hom_eval₂, ha, aeval_def]
    congr 1
    ext c
    exact stalk_map_algebra_map_compat C x c
  have pred_trace : Transcendental F t := by
    rintro ⟨p, hp, existence_special_eigenvector⟩
    have h1 := (hunit p hp).map (algebraMap (C.X.presheaf.stalk x) C.field)
    rw [homogeneous_form_eval_diophantine_approximation_main_2, existence_special_eigenvector] at h1
    exact not_isUnit_zero h1
  obtain ⟨house_one_le_one_house_function_and_theta_polynomials, e, he⟩ := g.dedekind_valuation_local_props F C
  have hfin : FiniteDimensional F⟮t⟯ C.field := (g.separating_polynomial_def F C.field house_one_le_one_house_function_and_theta_polynomials).1 t pred_trace
  have hmem : ∀ y : C.field, (∃ b : C.X.presheaf.stalk x, algebraMap _ C.field b = y) →
      y ∈ (e x).1 := by
    intro y hy
    rw [← ValuationSubring.mem_toSubring, (he x).1]
    exact hy
  have hsub : ∀ y ∈ F⟮t⟯, y ∈ (e x).1 := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F y).1 hy
    by_cases hs : s = 0
    · simp [hs]
    · obtain ⟨u, hu⟩ := hunit s hs
      apply hmem
      refine ⟨r.eval₂ (card_le_pow_self C x) a * ↑u⁻¹, ?_⟩
      rw [map_mul, homogeneous_form_eval_diophantine_approximation_main_2, div_eq_mul_inv, map_units_inv, hu, homogeneous_form_eval_diophantine_approximation_main_2]
  have htop : (e x).1 = ⊤ := by
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
    let ψ : F⟮t⟯ →+* (e x).1 :=
      (algebraMap F⟮t⟯ C.field).codRestrict (e x).1 (fun z => hsub z z.2)
    have hW : IsIntegral (e x).1 y := by
      obtain ⟨p, pm_intertwining, hp⟩ := hint
      refine ⟨p.map ψ, pm_intertwining.map ψ, ?_⟩
      rw [eval₂_map]
      exact hp
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
    rw [← hw]
    exact w.2
  have h_in_ideal_prod : (e (genericPoint C.X)).1 = ⊤ := by
    by_contra h
    exact ((he _).2 h).2 rfl
  exact e.injective (Subtype.ext (htop.trans h_in_ideal_prod.symm))

lemma field_to_complex_is_local_hom (K : Type) [Field K] (χ : K →+* ℂ) : IsLocalHom χ :=
  ⟨fun a h => isUnit_iff_ne_zero.2 (fun h0 => by simp [h0] at h)⟩

lemma generic_stalk_local_hom_property
    (χ : C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ)
    [IsLocalHom χ.hom] (f : C.field) :
    maps_to_approximation_maps (Spec.map χ ≫ C.X.fromSpecStalk (genericPoint C.X)) f (χ f) := by
  obtain ⟨U, hU, u, hu⟩ := C.X.presheaf.exists_germ_eq f
  have existence_special_eigenvector := congrArg Sigma.fst ((SpecToEquivOfLocalRing C.X (CommRingCat.of ℂ)).apply_symm_apply
    ⟨genericPoint C.X, χ, inferInstance⟩)
  refine ⟨C.X.presheaf.germ U _ ?_ u, ?_, ?_⟩
  · convert hU using 1
    exact existence_special_eigenvector
  · change (C.X.presheaf.germ U _ _ ≫ C.X.presheaf.stalkSpecializes _).hom u = f
    rw [TopCat.Presheaf.germ_stalkSpecializes]
    exact hu
  · rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk,
      CommRingCat.comp_apply, hu]

lemma stalk_morphism_factors_through_generic (x : C.X) (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ)
    (hx : x = genericPoint C.X) :
    ∃ χ : C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ,
      Spec.map φ ≫ C.X.fromSpecStalk x = Spec.map χ ≫ C.X.fromSpecStalk (genericPoint C.X) ∧
      ∀ a, φ a = χ (algebraMap _ C.field a) := by
  subst hx
  exact ⟨φ, rfl, fun a => by rw [generic_stalk_algebra_map_id]⟩

lemma tsum_equality_over_spec_and_char (g : large_curve_properties_bundle) [NumberField F] (σ : F →+* ℂ) (m : ℕ)
    {n : ℕ} (s : Fin n → C.field) (t : C.field) (w : Fin n → ℂ) (T : ℂ)
    (hT : ∀ p : F[X], p.eval₂ σ T = 0 → p = 0) :
    ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      maps_to_approximation_maps q.1 t T ∧ ∀ j, maps_to_approximation_maps q.1 (s j) (q.2 j)}, ‖∑ j, w j * q.1.2 j‖ₑ ^ (2 / m : ℝ) =
    ∑' χ : {χ : padic_norm_bounds C.field σ // χ.1 t = T}, ‖∑ j, w j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ) := by
  have loc : ∀ χ : padic_norm_bounds C.field σ,
      IsLocalHom (CommRingCat.ofHom (R := C.field) χ.1 :
        C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ).hom :=
    fun χ => field_to_complex_is_local_hom C.field χ.1
  let f : {χ : padic_norm_bounds C.field σ // χ.1 t = T} → {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
      q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ maps_to_approximation_maps q.1 t T ∧ ∀ j, maps_to_approximation_maps q.1 (s j) (q.2 j)} :=
    fun χ => ⟨(Spec.map (CommRingCat.ofHom (R := C.field) χ.1.1 :
        C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ) ≫
          C.X.fromSpecStalk (genericPoint C.X), fun j => χ.1.1 (s j)),
      (over_iff_pullback_eq C σ _ _).2 χ.1.2,
      by
        have := loc χ.1
        obtain ⟨χ, hχ⟩ := χ
        subst hχ
        exact generic_stalk_local_hom_property C _ t,
      fun j => by have := loc χ.1; exact generic_stalk_local_hom_property C _ (s j)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨χ₁, h₁⟩, _⟩ ⟨⟨χ₂, h₂⟩, _⟩ h
      have h1 := congrArg (fun q => q.1.1) h
      have h2 : (⟨genericPoint C.X, (CommRingCat.ofHom (R := C.field) χ₁ :
            C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ), loc ⟨χ₁, h₁⟩⟩ :
            Σ x, {f : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ // IsLocalHom f.hom}) =
          ⟨genericPoint C.X, (CommRingCat.ofHom (R := C.field) χ₂ :
            C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ), loc ⟨χ₂, h₂⟩⟩ :=
        (SpecToEquivOfLocalRing C.X (CommRingCat.of ℂ)).symm.injective h1
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at h2
      have h3 : χ₁ = χ₂ := congrArg CommRingCat.Hom.hom h2
      subst h3
      rfl
    · rintro ⟨⟨q₀, c⟩, over_field, hvt, hvs⟩
      obtain ⟨a, ha, h_26⟩ := hvt
      have hq := Scheme.Spec_stalkClosedPointTo_fromSpecStalk q₀
      have h_copy_3 := over_field
      rw [← hq] at h_copy_3
      have hx := transcendental_implies_generic_point C g σ _ (Scheme.stalkClosedPointTo q₀)
        ((over_iff_pullback_eq C σ _ _).1 h_copy_3)
        t T hT a ha h_26
      obtain ⟨χ, stalk_factorization, hχ⟩ := stalk_morphism_factors_through_generic C _ (Scheme.stalkClosedPointTo q₀) hx
      rw [stalk_factorization] at h_copy_3
      have h_next_component := (over_iff_pullback_eq C σ _ _).1 h_copy_3
      refine ⟨⟨⟨χ.hom, h_next_component⟩, ?_⟩, ?_⟩
      · change χ t = T
        rw [← ha, ← hχ, h_26]
      · apply Subtype.ext
        apply Prod.ext
        · exact stalk_factorization.symm.trans hq
        · funext j
          obtain ⟨b, hb, hbc⟩ := hvs j
          change χ (s j) = c j
          rw [← hb, ← hχ, hbc]
  calc _ = ∑' χ : {χ : padic_norm_bounds C.field σ // χ.1 t = T},
        (fun q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
          maps_to_approximation_maps q.1 t T ∧ ∀ j, maps_to_approximation_maps q.1 (s j) (q.2 j)} => ‖∑ j, w j * q.1.2 j‖ₑ ^ (2 / m : ℝ)) (f χ) :=
        (Equiv.tsum_eq (Equiv.ofBijective f hf) _).symm
    _ = _ := rfl

theorem h_vanishes_on_U (g : large_curve_properties_bundle) : irreducibility_height_bounds := by
  intro F _ _ C a σ m n s t w _
  unfold to_function_integral character_integral_power_mean
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1
  apply lintegral_congr_ae
  have hA : {T : ℂ | ∃ p : F[X], p ≠ 0 ∧ p.eval₂ σ T = 0}.Countable := by
    refine (Algebraic.countable ℚ ℂ).mono ?_
    rintro T ⟨p, hp, hpT⟩
    let _ : Algebra F ℂ := σ.toAlgebra
    have : IsScalarTower ℚ F ℂ :=
      IsScalarTower.of_algebraMap_eq fun q => by simp [RingHom.algebraMap_toAlgebra]
    have h1 : IsAlgebraic F T := ⟨p, hp, hpT⟩
    exact h1.restrictScalars (R := ℚ)
  have hae : ∀ᵐ T ∂(volume : Measure ℂ), T ∉ {T : ℂ | ∃ p : F[X], p ≠ 0 ∧ p.eval₂ σ T = 0} :=
    measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero volume)
  filter_upwards [hae] with T hT
  exact tsum_equality_over_spec_and_char C g σ m s t w T (fun p hp => by_contra fun h => hT ⟨p, h, hp⟩)

end stalk_map_generic_point_factorization

theorem stalk_map_generic_point_factorization : implication_to_extended_scheme_height_properties_4 := stalk_map_generic_point_factorization.h_vanishes_on_U

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties

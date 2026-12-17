import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



open CategoryTheory AlgebraicGeometry geometric_setup_field_extension_valuation
theorem affine_open_pushout_condition {Φ : geometric_setup_field_extension_valuation} {E : Type} [Field E] (φ : Φ.pullback_context E) (P : Φ.affine_cover_pair)
    (hV : ⊤ ≤ φ.t ⁻¹ᵁ P.V) :
    IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    IsPushout (Φ.π.appLE P.V P.U P.le) (φ.t.appLE P.V ⊤ hV)
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl) (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top) := by
  have H := Scheme.Hom.isPullback_resLE φ.isPullback (US := P.V) (UT := ⊤) (UX := P.U) hV P.le
    (UY := φ.i ⁻¹ᵁ P.U) (by simp)
  have : IsAffine P.U := P.affine
  have : IsAffine P.V := P.is_affine_open_3
  have : IsAffine (⊤ : (Spec (.of E)).Opens) := isAffineOpen_top _
  refine ⟨IsAffine.of_isPullback H, ?_⟩
  have : IsAffine (φ.i ⁻¹ᵁ P.U) := IsAffine.of_isPullback H
  refine (isPushout_appTop_of_isPullback H).of_iso P.V.topIso P.U.topIso
    (⊤ : (Spec (.of E)).Opens).topIso
    (φ.i ⁻¹ᵁ P.U).topIso ?_ ?_ ?_ ?_
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm

theorem generic_point_germ_property (Y : Scheme.{0}) [IsIntegral Y] (W : Y.Opens)
    (h : genericPoint Y ∈ W)
    (s : Γ(Y, W)) : stalk_value_at_closed_point (generic_point_to_integral_scheme Y) s (Y.presheaf.germ W (genericPoint Y) h s) := by
  have e : generic_point_to_integral_scheme Y = Spec.map (𝟙 _) ≫ Y.fromSpecStalk (genericPoint Y) := by simp [generic_point_to_integral_scheme]
  unfold stalk_value_at_closed_point
  rw [e]
  have h' : (Spec.map (𝟙 (Y.presheaf.stalk (genericPoint Y))) ≫ Y.fromSpecStalk (genericPoint Y))
      (IsLocalRing.closedPoint _) ∈ W := by simpa using h
  refine ⟨h', ?_⟩
  have := ConcreteCategory.congr_hom
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
      (𝟙 (Y.presheaf.stalk (genericPoint Y))) W h') s
  rw [CategoryTheory.comp_apply] at this
  exact this

theorem spec_field_point_germ_property {T : Scheme.{0}} {L : Type} [Field L] (t : Spec (.of L) ⟶ T)
    (V : T.Opens) (hV : ⊤ ≤ t ⁻¹ᵁ V) (g : Γ(T, V)) :
    stalk_value_at_closed_point t g ((Scheme.ΓSpecIso (.of L)).hom (t.appLE V ⊤ hV g)) := by
  have h : derivative_region t ∈ V := hV trivial
  refine ⟨h, ?_⟩
  have := ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo t V h) g
  rw [CategoryTheory.comp_apply] at this
  refine this.trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appLE, CategoryTheory.comp_apply]
  rfl

theorem spec_field_algebra_map_germ_identity {F : Type} [Field F] (C : smooth_proper_integral_curve F) (W : C.X.Opens)
    (h : genericPoint C.X ∈ W) (s : Γ(Spec (.of F), ⊤)) :
    algebraMap F C.field ((Scheme.ΓSpecIso (.of F)).hom s) =
      C.X.presheaf.germ W _ h (C.hom.appLE ⊤ W le_top s) := by
  show smooth_proper_integral_curve.section_ring_hom C.hom _ = _
  simp [smooth_proper_integral_curve.section_ring_hom, Scheme.Hom.appLE, Scheme.Hom.appTop]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem generic_point_eq (Y : Scheme.{0}) [IsIntegral Y] :
    derivative_region (generic_point_to_integral_scheme Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

theorem q_map_generic_point_identity {Φ : geometric_setup_field_extension_valuation} {E : Type} [Field E] (φ : Φ.pullback_context E) :
    derivative_region φ.q = φ.i (genericPoint φ.C.X) := by
  show φ.i (derivative_region (generic_point_to_integral_scheme φ.C.X)) = _
  rw [generic_point_eq]

theorem valuation_ring_top_le_preimage {Φ : geometric_setup_field_extension_valuation} {E : Type} [Field E] (φ : Φ.pullback_context E) (P : Φ.affine_cover_pair)
    (h : derivative_region φ.q ∈ P.U) : ⊤ ≤ φ.t ⁻¹ᵁ P.V := by
  intro x _
  have hx : x = φ.C.hom (genericPoint φ.C.X) := Subsingleton.elim _ _
  have hw : Φ.π (φ.i (genericPoint φ.C.X)) = φ.t (φ.C.hom (genericPoint φ.C.X)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, φ.isPullback.w]
  show φ.t x ∈ P.V
  rw [hx, ← hw]
  exact P.le (q_map_generic_point_identity φ ▸ h)

theorem germ_valuation_membership (main_result_279 : evaluation_at_maximal_ideal) (quasi_theta_properties : affine_open_valuation_axioms) {Φ : geometric_setup_field_extension_valuation}
    {E : Type} [Field E] (φ : Φ.pullback_context E) (P : Φ.affine_cover_pair) (h : derivative_region φ.q ∈ P.U)
    (hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U) (b : P.B) :
    stalk_eval_at_point φ.q (P.ι b) (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) := by
  have hu : derivative_region (generic_point_to_integral_scheme φ.C.X) ∈ φ.i ⁻¹ᵁ P.U := by
    rw [generic_point_eq]; exact hg
  have hs := ((quasi_theta_properties φ.C.X (φ.i ⁻¹ᵁ P.U) φ.C.field).1 (generic_point_to_integral_scheme φ.C.X)).2.2 Φ.X φ.i P.U
    le_rfl b
    (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) hu
  exact ((main_result_279 Φ.X φ.C.field φ.q).2.1 P.U P.mem b _ h).2
    (hs.1 (generic_point_germ_property _ _ hg _))

theorem six_hypothesis_local_ring_hom_extension : six_hypotheses_to_local_ring_hom_extension := by
  intro _ _ main_result_279 quasi_theta_properties _ _ Φ E _ _ φ P
  refine ⟨fun h => ?_, fun t ρ hr => ?_⟩
  · have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
      show φ.i _ ∈ P.U
      rw [← q_map_generic_point_identity]
      exact h
    have htop := valuation_ring_top_le_preimage φ P h
    refine ⟨(φ.t.appLE P.V ⊤ htop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom,
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl ≫ φ.C.X.presheaf.germ _ _ hg).hom, h, fun g => ?_,
      fun b => ?_⟩
    · exact spec_field_point_germ_property φ.t P.V htop g
    · exact germ_valuation_membership main_result_279 quasi_theta_properties φ P h hg b
  obtain ⟨h, ht, hρ⟩ := hr
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
    show φ.i _ ∈ P.U
    rw [← q_map_generic_point_identity]
    exact h
  have htop := valuation_ring_top_le_preimage φ P h
  obtain ⟨normalized_ratio_eq_p, hpo⟩ := affine_open_pushout_condition φ P htop
  let type_g := φ.C.X.presheaf.germ (φ.i ⁻¹ᵁ P.U) _ hg
  have full_sum_bounds_and_degree_inequality : ∀ b, ρ b = type_g (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b) := by
    intro b
    obtain ⟨⟨ψ, hψ, -⟩, -⟩ := main_result_279 Φ.X φ.C.field φ.q
    obtain ⟨h1, e1⟩ := (hψ _ _).1 (hρ b)
    obtain ⟨h2, e2⟩ := (hψ _ _).1 (germ_valuation_membership main_result_279 quasi_theta_properties φ P h hg b)
    exact e1.symm.trans e2
  have index_type_sum_torus_fourier_theta_series : ∀ g, t g = (Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop g) := by
    intro g
    obtain ⟨h1, e1⟩ := ht g
    obtain ⟨h2, e2⟩ := spec_field_point_germ_property φ.t P.V htop g
    exact e1.symm.trans e2
  have doubled_fin : ∀ c : E, algebraMap E φ.C.field c =
      type_g (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top ((Scheme.ΓSpecIso (.of E)).inv c)) := by
    intro c
    rw [← spec_field_algebra_map_germ_identity φ.C _ hg]
    simp
  have hw : ∀ a, φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl (Φ.π.appLE P.V P.U P.le a) =
      φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top (φ.t.appLE P.V ⊤ htop a) := by
    intro a
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hpo.w]
  have h_span_relation_cone : ρ.comp (algebraMap P.A P.B) = (algebraMap E φ.C.field).comp t := by
    refine RingHom.ext fun a => ?_
    refine (full_sum_bounds_and_degree_inequality (Φ.π.appLE P.V P.U P.le a)).trans ((congrArg type_g (hw a)).trans ?_)
    show _ = algebraMap E φ.C.field (t a)
    rw [index_type_sum_torus_fourier_theta_series a, doubled_fin]
    simp
  have hsub : ∀ x ∈ Algebra.adjoin E (Set.range ρ), x ∈ Set.range type_g := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨_, (full_sum_bounds_and_degree_inequality b).symm⟩
    | algebraMap r => exact ⟨_, (doubled_fin r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  let h_cubic_bound_12 := Algebra.adjoin E (Set.range ρ)
  let beta_r_times_V_b1_eq_M1_c_minus_a : Γ(Φ.X, P.U) ⟶ CommRingCat.of h_cubic_bound_12 :=
    CommRingCat.ofHom (ρ.codRestrict h_cubic_bound_12 fun b => Algebra.subset_adjoin ⟨b, rfl⟩)
  let orthogonal_complement_factorization : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of h_cubic_bound_12 :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E h_cubic_bound_12)
  have kw : Φ.π.appLE P.V P.U P.le ≫ beta_r_times_V_b1_eq_M1_c_minus_a = φ.t.appLE P.V ⊤ htop ≫ orthogonal_complement_factorization := by
    ext a
    show ρ (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E φ.C.field ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun h_span_relation_cone a).trans (congrArg (algebraMap E φ.C.field) (index_type_sum_torus_fourier_theta_series a))
  have complex_sign_to_zmod2 : ∀ a, type_g a = ((hpo.desc beta_r_times_V_b1_eq_M1_c_minus_a orthogonal_complement_factorization kw) a : h_cubic_bound_12) := by
    have : hpo.desc beta_r_times_V_b1_eq_M1_c_minus_a orthogonal_complement_factorization kw ≫ CommRingCat.ofHom h_cubic_bound_12.val.toRingHom = type_g := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc]
        ext b
        exact full_sum_bounds_and_degree_inequality b
      · rw [hpo.inr_desc_assoc]
        ext s
        exact spec_field_algebra_map_germ_identity φ.C _ hg s
    intro a
    rw [← this]
    rfl
  have cone_witt_cond : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = degree_submodule (φ.i ⁻¹ᵁ P.U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := hsub x hx
      exact ⟨hg, a, rfl⟩
    · rintro ⟨h', a, rfl⟩
      show type_g a ∈ _
      rw [complex_sign_to_zmod2 a]
      exact ((hpo.desc beta_r_times_V_b1_eq_M1_c_minus_a orthogonal_complement_factorization kw) a).2
  have h_adjoin_top : IntermediateField.adjoin E (Set.range ρ) = ⊤ := by
    have : Nonempty (φ.i ⁻¹ᵁ P.U) := ⟨⟨_, hg⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen φ.C.X _ normalized_ratio_eq_p
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(φ.C.X, φ.i ⁻¹ᵁ P.U)) x
    have mem : ∀ c : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U),
        algebraMap _ φ.C.field c ∈ IntermediateField.adjoin E (Set.range ρ) := by
      intro c
      apply IntermediateField.algebra_adjoin_le_adjoin
      show type_g c ∈ _
      rw [complex_sign_to_zmod2 c]
      exact ((hpo.desc beta_r_times_V_b1_eq_M1_c_minus_a orthogonal_complement_factorization kw) c).2
    exact div_mem (mem a) (mem b)
  refine ⟨⟨h_span_relation_cone, h_adjoin_top⟩, normalized_ratio_eq_p, cone_witt_cond, fun R _ _ ν hν => ?_⟩
  let sheaf_morphism : Γ(Φ.X, P.U) ⟶ CommRingCat.of R := CommRingCat.ofHom ν
  let ring_map : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of R :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E R)
  have h_pi_factor_eq : Φ.π.appLE P.V P.U P.le ≫ sheaf_morphism = φ.t.appLE P.V ⊤ htop ≫ ring_map := by
    ext a
    show ν (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E R ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hν a).trans (congrArg (algebraMap E R) (index_type_sum_torus_fourier_theta_series a))
  let d := hpo.desc sheaf_morphism ring_map h_pi_factor_eq
  have hinj : Function.Injective type_g := germ_injective_of_isIntegral _ _ hg
  let e : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U) ≃+* type_g.hom.range := RingEquiv.ofBijective type_g.hom.rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), type_g.hom.rangeRestrict_surjective⟩
  let incl : h_cubic_bound_12 →+* type_g.hom.range :=
    h_cubic_bound_12.val.toRingHom.codRestrict _ fun w => RingHom.mem_range.2 (hsub w.1 w.2)
  let mu_is_nonzero : h_cubic_bound_12 →+* R := d.hom.comp (e.symm.toRingHom.comp incl)
  have he : ∀ a (w : h_cubic_bound_12), type_g a = w → e.symm (incl w) = a := by
    intro a w haw
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact haw.symm
  refine ⟨{ mu_is_nonzero with commutes' := fun c => ?_ }, fun a => ?_⟩
  · show d (e.symm (incl (algebraMap E h_cubic_bound_12 c))) = algebraMap E R c
    rw [he _ (algebraMap E h_cubic_bound_12 c) (doubled_fin c).symm]
    have := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (.of E)).inv c)) (hpo.inr_desc sheaf_morphism ring_map h_pi_factor_eq)
    exact this.trans (by simp [ring_map])
  · show d (e.symm (incl ⟨ρ a, _⟩)) = ν a
    rw [he _ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ (full_sum_bounds_and_degree_inequality a).symm]
    have := congrArg (fun m => m.hom a) (hpo.inl_desc sheaf_morphism ring_map h_pi_factor_eq)
    exact this

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data

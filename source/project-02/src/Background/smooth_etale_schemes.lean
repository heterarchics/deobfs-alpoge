import Mathlib
import Background.ideal_sheaf_localization_4
import Background.affine_open_neighborhoods
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem opposite_open_morphism_trivial {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) : f = g := by
  apply Quiver.Hom.unop_inj
  apply Subsingleton.elim

private theorem presheaf_map_equal_on_opens {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) :
    X.presheaf.map f = X.presheaf.map g := by
  rw [opposite_open_morphism_trivial f g]

private theorem restriction_commutes_with_top_iso {X : Scheme.{u}} {V W : X.Opens} (h : W ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ W.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((presheaf_map_equal_on_opens _ _).trans (X.presheaf.map_comp _ _))

private theorem smooth_implies_ring_smooth {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) :
    RingHom.Smooth (CommRingCat.Hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
  have : IsAffine V.toScheme := hV
  have hfac : V.toScheme.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p)) =
        V.ι ≫ p := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
    simp
  have h3 := congrArg
    (fun f : V.toScheme ⟶ Spec (CommRingCat.of k) => V.toScheme.isoSpec.inv ≫ f) hfac
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h3
  have h2 : AlgebraicGeometry.Smooth
      (Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
    rw [h3]
    infer_instance
  exact AlgebraicGeometry.HasRingHomProperty.Spec_iff.mp h2

private theorem sections_cover_basic_opens {X : Scheme.{u}} {U : X.Opens}
    (x : X) (hx : x ∈ U) (s : Set Γ(X, U)) (hs : Ideal.span s = ⊤) :
    ∃ t ∈ s, x ∈ X.basicOpen t := by
  by_contra hcon
  push Not at hcon
  have : IsLocalRing (X.presheaf.stalk x) := inferInstance
  have norm_sq_eq_3 : ∀ t ∈ s, t ∈ Ideal.comap (X.presheaf.germ U x hx).hom
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) := by
    intro t ht
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    refine hcon t ht ((X.mem_basicOpen t x hx).mpr ?_)
    exact hunit
  have hle := Ideal.span_le.mpr norm_sq_eq_3
  rw [hs] at hle
  have h1 := hle (Submodule.mem_top : (1 : Γ(X, U)) ∈ ⊤)
  rw [Ideal.mem_comap, map_one] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem submersive_presentation_implies_etale_multivar {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    {ι σ : Type} [Finite ι] [Finite σ] (P : Algebra.SubmersivePresentation k S ι σ) :
    ∃ (n : ℕ) (v : ULift.{u} (Fin n) → S),
      RingHom.Etale (MvPolynomial.eval₂Hom (algebraMap k S) v) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  obtain ⟨n, ⟨g_at_base⟩⟩ := Finite.exists_equiv_fin ((Set.range P.map)ᶜ : Set ι)
  obtain ⟨e, he⟩ : ∃ e : σ ⊕ ULift.{u} (Fin n) ≃ ι, ∀ s, e (Sum.inl s) = P.map s :=
    ⟨(Equiv.sumCongr (Equiv.ofInjective P.map P.map_inj)
        ((g_at_base.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm).symm)).trans
          (Equiv.Set.sumCompl (Set.range P.map)), fun s => rfl⟩
  refine ⟨n, fun t => P.val (e (Sum.inr t)), ?_⟩
  let : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) S :=
    (MvPolynomial.eval₂Hom (algebraMap k S) fun t => P.val (e (Sum.inr t))).toAlgebra
  have halg : ∀ z : MvPolynomial (ULift.{u} (Fin n)) k,
      algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) S z =
        MvPolynomial.eval₂Hom (algebraMap k S) (fun t => P.val (e (Sum.inr t))) z := fun _ => rfl
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) S := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [halg]
    simp
  obtain ⟨Φ, phi_map_eq, h_phi_eq_4, card_bound_12⟩ :
      ∃ Φ : MvPolynomial ι k →+* MvPolynomial σ (MvPolynomial (ULift.{u} (Fin n)) k),
        (∀ s, Φ (MvPolynomial.X (e (Sum.inl s))) = MvPolynomial.X s) ∧
        (∀ t, Φ (MvPolynomial.X (e (Sum.inr t))) = MvPolynomial.C (MvPolynomial.X t)) ∧
        (∀ a : k, Φ (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a)) := by
    refine ⟨((MvPolynomial.aeval (fun i => Sum.elim (fun s => MvPolynomial.X s)
        (fun t => MvPolynomial.C (MvPolynomial.X t)) (e.symm i)) :
          MvPolynomial ι k →ₐ[k] MvPolynomial σ (MvPolynomial (ULift.{u} (Fin n)) k))).toRingHom,
      ?_, ?_, ?_⟩
    · intro s; simp
    · intro t; simp
    · intro a
      simp [MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply k (MvPolynomial (ULift.{u} (Fin n)) k)
          (MvPolynomial σ (MvPolynomial (ULift.{u} (Fin n)) k))]
  have h_surj_7 : ∀ i : ι, (∃ s, i = e (Sum.inl s)) ∨ (∃ t, i = e (Sum.inr t)) := by
    intro i
    rcases h : e.symm i with s | t
    · exact Or.inl ⟨s, by rw [← h, e.apply_symm_apply]⟩
    · exact Or.inr ⟨t, by rw [← h, e.apply_symm_apply]⟩
  have h_phi_surj : Function.Surjective Φ := by
    intro z
    induction z using MvPolynomial.induction_on with
    | C q =>
        induction q using MvPolynomial.induction_on with
        | C a => exact ⟨MvPolynomial.C a, card_bound_12 a⟩
        | add q₁ q₂ h₁ h₂ =>
            obtain ⟨x, hx⟩ := h₁
            obtain ⟨y, hy⟩ := h₂
            exact ⟨x + y, by rw [map_add, hx, hy, ← map_add]⟩
        | mul_X q t hq =>
            obtain ⟨x, hx⟩ := hq
            exact ⟨x * MvPolynomial.X (e (Sum.inr t)), by rw [map_mul, hx, h_phi_eq_4, ← map_mul]⟩
    | add z₁ z₂ h₁ h₂ =>
        obtain ⟨x, hx⟩ := h₁
        obtain ⟨y, hy⟩ := h₂
        exact ⟨x + y, by rw [map_add, hx, hy]⟩
    | mul_X z s hz =>
        obtain ⟨x, hx⟩ := hz
        exact ⟨x * MvPolynomial.X (e (Sum.inl s)), by rw [map_mul, hx, phi_map_eq]⟩
  have hA : ∀ y : P.Ring, algebraMap P.Ring S y = MvPolynomial.aeval P.val y :=
    fun y => Algebra.Generators.algebraMap_apply _ y
  have h_forall_i_3 : ∀ i : ι,
      (MvPolynomial.aeval (fun s => P.val (e (Sum.inl s)))) (Φ (MvPolynomial.X i)) = P.val i := by
    intro i
    rcases h_surj_7 i with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · rw [phi_map_eq, MvPolynomial.aeval_X]
    · rw [h_phi_eq_4, MvPolynomial.aeval_C, halg]
      simp
  have hcomp : ∀ z : MvPolynomial ι k,
      (MvPolynomial.aeval (fun s => P.val (e (Sum.inl s)))) (Φ z) =
        MvPolynomial.aeval P.val z := by
    intro z
    induction z using MvPolynomial.induction_on with
    | C a =>
        rw [card_bound_12, MvPolynomial.aeval_C, halg, MvPolynomial.aeval_C]
        simp
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X z i hz => simp only [map_mul, hz, h_forall_i_3, MvPolynomial.aeval_X]
  have h_forall_sigma : ∀ (s : σ) (i : ι),
      MvPolynomial.pderiv s (Φ (MvPolynomial.X i)) =
        Φ (MvPolynomial.pderiv (P.map s) (MvPolynomial.X i)) := by
    intro s i
    rcases h_surj_7 i with ⟨s', rfl⟩ | ⟨t, rfl⟩
    · rw [phi_map_eq, he]
      by_cases hss : s = s'
      · subst hss
        rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_one]
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hss),
          MvPolynomial.pderiv_X_of_ne (fun hh => hss (P.map_inj hh).symm), map_zero]
    · have kernel_nonzero : e (Sum.inr t) ≠ P.map s := by
        intro hh
        have hsum : (Sum.inr t : σ ⊕ ULift.{u} (Fin n)) = Sum.inl s := by
          apply e.injective
          rw [hh, he]
        simp at hsum
      rw [h_phi_eq_4, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne kernel_nonzero, map_zero]
  have hpd : ∀ (s : σ) (q : MvPolynomial ι k),
      MvPolynomial.pderiv s (Φ q) = Φ (MvPolynomial.pderiv (P.map s) q) := by
    intro s q
    induction q using MvPolynomial.induction_on with
    | C a => rw [card_bound_12, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X q i hq => simp only [map_mul, MvPolynomial.pderiv_mul, map_add, hq, h_forall_sigma]
  have surjective_map_2 : Function.Surjective
      (MvPolynomial.aeval (R := MvPolynomial (ULift.{u} (Fin n)) k)
        (fun s => P.val (e (Sum.inl s)))) := by
    intro s
    exact ⟨Φ (P.σ' s), by rw [hcomp, P.aeval_val_σ']⟩
  let G : Algebra.Generators (MvPolynomial (ULift.{u} (Fin n)) k) S σ :=
    Algebra.Generators.ofSurjective (fun s => P.val (e (Sum.inl s))) surjective_map_2
  have h_g_eq_2 : G.val = fun s => P.val (e (Sum.inl s)) := rfl
  have h_ib_result : Ideal.span (Set.range fun j => Φ (P.relation j)) = G.ker := by
    have h1 : (Set.range fun j => Φ (P.relation j)) = ⇑Φ '' Set.range P.relation :=
      Set.range_comp _ _
    have h2 : P.ker = Ideal.comap Φ G.ker := by
      rw [Algebra.Generators.ker_eq_ker_aeval_val, Algebra.Generators.ker_eq_ker_aeval_val]
      ext z
      simp only [Ideal.mem_comap, RingHom.mem_ker, h_g_eq_2, hcomp]
    rw [h1, ← Ideal.map_span, P.span_range_relation_eq_ker, h2,
      Ideal.map_comap_of_surjective Φ h_phi_surj]
  obtain ⟨Q, map_q_eq_eg, not_in_vanishing_ideal, h_coeff_in_closure⟩ :
      ∃ Q : Algebra.PreSubmersivePresentation (MvPolynomial (ULift.{u} (Fin n)) k) S σ σ,
        (∀ i, Q.map i = i) ∧ (∀ j, Q.relation j = Φ (P.relation j)) ∧
        (∀ z, algebraMap Q.Ring S z =
          MvPolynomial.aeval (fun s => P.val (e (Sum.inl s))) z) :=
    ⟨{ toGenerators := G
       relation := fun j => Φ (P.relation j)
       span_range_relation_eq_ker := h_ib_result
       map := id
       map_inj := Function.injective_id },
      fun i => rfl, fun j => rfl, fun z => Algebra.Generators.algebraMap_apply G z⟩
  have h_matrix_def_2 : ∀ i j, Q.jacobiMatrix i j = Φ (P.jacobiMatrix i j) := by
    intro i j
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, map_q_eq_eg, not_in_vanishing_ideal]
    exact hpd i (P.relation j)
  have det_bound_divisibility : Φ P.jacobiMatrix.det = Q.jacobiMatrix.det := by
    rw [RingHom.map_det Φ P.jacobiMatrix,
      show Q.jacobiMatrix = P.jacobiMatrix.map ⇑Φ from Matrix.ext fun i j => h_matrix_def_2 i j]
    rfl
  have det_ratio_eq : Q.jacobian = P.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hA, h_coeff_in_closure, ← det_bound_divisibility, hcomp]
  have hunit : IsUnit Q.jacobian := by
    rw [det_ratio_eq]
    exact P.jacobian_isUnit
  have : Algebra.IsStandardSmoothOfRelativeDimension 0
      (MvPolynomial (ULift.{u} (Fin n)) k) S := by
    refine ⟨σ, σ, inferInstance, inferInstance, ⟨Q, hunit⟩, ?_⟩
    simp [Algebra.Presentation.dimension]
  show Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) k) S
  infer_instance

private theorem tale_chart_restriction_compatibility {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    {V : X.Opens} (hVU : V ≤ U) :
    (X.homOfLE hVU ≫ c.map) ≫ affine_space_structure_morphism k m = V.ι ≫ p := by
  rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, Scheme.homOfLE_ι]

private theorem tale_chart_restriction_is_etale {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    {V : X.Opens} (hVU : V ≤ U) :
    AlgebraicGeometry.Etale (X.homOfLE hVU ≫ c.map) := by
  have := c.etale_map
  infer_instance

def tale_chart_data.restrict_embedding_to_smaller_subalgebra {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    {V : X.Opens} (hVU : V ≤ U) : tale_chart_data p V m where
  map := X.homOfLE hVU ≫ c.map
  tale_chart_commute := tale_chart_restriction_compatibility c hVU
  etale_map := tale_chart_restriction_is_etale c hVU

@[simp]
theorem tale_chart_data.tale_chart_restrict_map_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.restrict_embedding_to_smaller_subalgebra hVU).map = X.homOfLE hVU ≫ c.map := rfl

private theorem affine_space_hom_vector_projection {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) {m : ℕ}
    (v : ULift.{u} (Fin m) → U.toScheme.presheaf.obj (op ⊤)) :
    AffineSpace.homOfVector (U.ι ≫ p) v ≫ affine_space_structure_morphism k m = U.ι ≫ p := by
  simp

def tale_chart_data.polynomial_eval_map {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) {m : ℕ}
    (v : ULift.{u} (Fin m) → U.toScheme.presheaf.obj (op ⊤))
    (he : AlgebraicGeometry.Etale (AffineSpace.homOfVector (U.ι ≫ p) v)) :
    tale_chart_data p U m where
  map := AffineSpace.homOfVector (U.ι ≫ p) v
  tale_chart_commute := affine_space_hom_vector_projection p U v
  etale_map := he

@[simp]
theorem tale_chart_data.tale_chart_of_affine_space_hom_map_eq {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) {m : ℕ}
    (v : ULift.{u} (Fin m) → U.toScheme.presheaf.obj (op ⊤))
    (he : AlgebraicGeometry.Etale (AffineSpace.homOfVector (U.ι ≫ p) v)) :
    (tale_chart_data.polynomial_eval_map p U v he).map = AffineSpace.homOfVector (U.ι ≫ p) v := rfl

theorem smooth_point_has_local_etale_chart {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    ∃ (U : X.Opens) (m : ℕ), x ∈ U ∧ IsAffineOpen U ∧ Nonempty (tale_chart_data p U m) := by
  classical
  obtain ⟨V, hxV, hV⟩ := Scheme.exists_affine_open_containing_point_basic (X := X) x
  have : IsAffine V.toScheme := hV
  set ring_hom : CommRingCat.of k ⟶ Γ(V.toScheme, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p) with h_iso_inv
  set eval_in_v : CommRingCat.of k ⟶ Γ(X, V) := ring_hom ≫ V.topIso.hom with h_ring_hom_3
  have smooth_subscheme_comp : RingHom.Smooth eval_in_v.hom := by
    have h1 : RingHom.Smooth ring_hom.hom := smooth_implies_ring_smooth p V hV
    have h2 := RingHom.Smooth.respectsIso.left ring_hom.hom V.topIso.commRingCatIsoToRingEquiv h1
    rw [h_ring_hom_3, CommRingCat.hom_comp]
    exact h2
  obtain ⟨s, h_deformation, hloc⟩ := RingHom.Smooth.locally_isStandardSmooth smooth_subscheme_comp
  obtain ⟨t, height_one_spectrum_of_maximal, hxt⟩ := sections_cover_basic_opens x hxV s h_deformation
  have hUV : X.basicOpen t ≤ V := X.basicOpen_le t
  have hU : IsAffineOpen (X.basicOpen t) := hV.basicOpen t
  have : IsAffine (X.basicOpen t).toScheme := hU
  set ring_hom_3 : CommRingCat.of k ⟶ Γ((X.basicOpen t).toScheme, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Scheme.Hom.appTop ((X.basicOpen t).ι ≫ p) with app_top_eq
  set psi_in_u : CommRingCat.of k ⟶ Γ(X, X.basicOpen t) :=
    ring_hom_3 ≫ (X.basicOpen t).topIso.hom with h_composed
  have presheaf_map_factorization : psi_in_u = eval_in_v ≫ X.presheaf.map (homOfLE hUV).op := by
    have e1 : (X.basicOpen t).ι ≫ p = X.homOfLE hUV ≫ (V.ι ≫ p) := by
      rw [← Category.assoc, Scheme.homOfLE_ι]
    rw [h_composed, app_top_eq, e1, Scheme.Hom.comp_appTop, h_ring_hom_3, h_iso_inv]
    simp only [Category.assoc]
    rw [restriction_commutes_with_top_iso]
  have h_standard_smooth : RingHom.IsStandardSmooth psi_in_u.hom := by
    have := hV.isLocalization_basicOpen t
    have h1 := RingHom.isStandardSmooth_respectsIso.left
      ((algebraMap Γ(X, V) (Localization.Away t)).comp eval_in_v.hom)
      (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t)
        Γ(X, X.basicOpen t)).toRingEquiv (hloc t height_one_spectrum_of_maximal)
    have h2 : (((IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t)
        Γ(X, X.basicOpen t)).toRingEquiv : Localization.Away t →+* Γ(X, X.basicOpen t)).comp
        ((algebraMap Γ(X, V) (Localization.Away t)).comp eval_in_v.hom)) = psi_in_u.hom := by
      rw [presheaf_map_factorization, CommRingCat.hom_comp]
      apply RingHom.ext
      intro a
      exact (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t)
        Γ(X, X.basicOpen t)).commutes (eval_in_v.hom a)
    rw [← h2]
    exact h1
  have is_standard_smooth : RingHom.IsStandardSmooth ring_hom_3.hom := by
    have h1 := RingHom.isStandardSmooth_respectsIso.left psi_in_u.hom
      (X.basicOpen t).topIso.symm.commRingCatIsoToRingEquiv h_standard_smooth
    have h3 : ring_hom_3 = psi_in_u ≫ (X.basicOpen t).topIso.inv := by
      rw [h_composed, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 : (((X.basicOpen t).topIso.symm.commRingCatIsoToRingEquiv :
        Γ(X, X.basicOpen t) →+* Γ((X.basicOpen t).toScheme, ⊤)).comp psi_in_u.hom) = ring_hom_3.hom := by
      rw [h3, CommRingCat.hom_comp]
      rfl
    rw [← h2]
    exact h1
  let : Algebra (CommRingCat.of k) Γ((X.basicOpen t).toScheme, ⊤) := ring_hom_3.hom.toAlgebra
  have hAlg : Algebra.IsStandardSmooth (CommRingCat.of k) Γ((X.basicOpen t).toScheme, ⊤) :=
    is_standard_smooth
  obtain ⟨⟨ι, σ, hσ, hι, ⟨P⟩⟩⟩ := hAlg
  have : Finite σ := hσ
  have : Finite ι := hι
  obtain ⟨n, v, frame_derivative_formula⟩ := submersive_presentation_implies_etale_multivar P
  set φ : CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) (CommRingCat.of k)) ⟶
      Γ((X.basicOpen t).toScheme, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom
      (algebraMap (CommRingCat.of k) Γ((X.basicOpen t).toScheme, ⊤)) v) with phi_def
  have : AlgebraicGeometry.Etale (Spec.map φ) :=
    AlgebraicGeometry.HasRingHomProperty.Spec_iff.mpr frame_derivative_formula
  have phi_eq_f_2 : CommRingCat.ofHom MvPolynomial.C ≫ φ = ring_hom_3 := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    show MvPolynomial.eval₂
        (algebraMap (CommRingCat.of k) Γ((X.basicOpen t).toScheme, ⊤)) v (MvPolynomial.C a)
      = ring_hom_3.hom a
    exact MvPolynomial.eval₂_C _ _ a
  have hcs : ((X.basicOpen t).toScheme.isoSpec.hom ≫ Spec.map φ ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).inv) ≫
        affine_space_structure_morphism k n = (X.basicOpen t).ι ≫ p := by
    rw [Category.assoc, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp, phi_eq_f_2,
      app_top_eq]
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
    simp
  exact ⟨X.basicOpen t, n, hxt, hU,
    ⟨⟨(X.basicOpen t).toScheme.isoSpec.hom ≫ Spec.map φ ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).inv, hcs, inferInstance⟩⟩⟩

theorem smooth_point_has_local_etale_chart_in_given_open {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X)
    (W : X.Opens) (hx : x ∈ W) :
    ∃ (U : X.Opens) (m : ℕ), x ∈ U ∧ U ≤ W ∧ IsAffineOpen U ∧ Nonempty (tale_chart_data p U m) := by
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := smooth_point_has_local_etale_chart p x
  have x_in_meet : x ∈ (U ⊓ W : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨f, h_deriv_ne, hxf⟩ := hU.exists_basicOpen_le (⟨x, x_in_meet⟩ : (U ⊓ W : X.Opens)) hxU
  have hle : X.basicOpen f ≤ U := X.basicOpen_le f
  exact ⟨X.basicOpen f, m, hxf, le_trans h_deriv_ne inf_le_right, hU.basicOpen f, ⟨c.restrict_embedding_to_smaller_subalgebra hle⟩⟩

end ideal_sheaf_smooth_resolution

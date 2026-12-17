import Mathlib
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.single_step_resolution
import Background.good_resolution_criterion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem spec_map_ideal_membership {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    (q : PrimeSpectrum B) (a : A) :
    a ∈ ((Spec.map ψ) q).asIdeal ↔ (ConcreteCategory.hom ψ) a ∈ q.asIdeal := Iff.rfl

private theorem vanishing_ideal_spec_map_preimage_eq_map {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ]
    (W : Set (PrimeSpectrum A)) :
    PrimeSpectrum.vanishingIdeal (⇑(Spec.map φ) ⁻¹' W)
      = Ideal.map (ConcreteCategory.hom φ) (PrimeSpectrum.vanishingIdeal W) := by
  have hinv : ∀ p : PrimeSpectrum (A : Type u),
      ((Spec.map φ) ((Spec.map (inv φ)) p) : PrimeSpectrum (A : Type u)) = p := by
    intro p
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    constructor
    · intro hmem
      have h1 : (ConcreteCategory.hom (inv φ)) ((ConcreteCategory.hom φ) a) ∈ p.asIdeal :=
        (spec_map_ideal_membership (inv φ) p _).mp ((spec_map_ideal_membership φ _ a).mp hmem)
      rwa [IsIso.hom_inv_id_apply] at h1
    · intro hmem
      refine (spec_map_ideal_membership φ _ a).mpr ?_
      refine (spec_map_ideal_membership (inv φ) p _).mpr ?_
      rw [IsIso.hom_inv_id_apply]
      exact hmem
  apply le_antisymm
  · intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    have hmem : (ConcreteCategory.hom (inv φ)) a ∈ PrimeSpectrum.vanishingIdeal W := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      have h1 : (Spec.map φ) ((Spec.map (inv φ)) p) ∈ W :=
        cast (congrArg (fun x : PrimeSpectrum (A : Type u) => x ∈ W) (hinv p)).symm hp
      exact (spec_map_ideal_membership (inv φ) p a).mp (ha _ h1)
    have h3 : (ConcreteCategory.hom φ) ((ConcreteCategory.hom (inv φ)) a) = a := by
      rw [IsIso.inv_hom_id_apply]
    have h5 := Ideal.mem_map_of_mem (ConcreteCategory.hom φ) hmem
    rwa [h3] at h5
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal]
    intro q hq
    exact (spec_map_ideal_membership φ q a).mp (ha _ hq)

private theorem vanishing_ideal_scheme_iso_affine_local {Y Y' : Scheme.{u}} (ψ : Y' ⟶ Y) [IsIso ψ]
    (T : Set Y) (U : Y.affineOpens) (hV : IsAffineOpen (ψ ⁻¹ᵁ (U : Y.Opens))) :
    PrimeSpectrum.vanishingIdeal (⇑hV.fromSpec ⁻¹' (⇑ψ ⁻¹' T))
      = Ideal.map (ConcreteCategory.hom (ψ.app (U : Y.Opens)))
          (PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' T)) := by
  have : IsIso (ψ.app (U : Y.Opens)) := inferInstance
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have happ : ψ.appLE (U : Y.Opens) (ψ ⁻¹ᵁ (U : Y.Opens)) le_rfl = ψ.app (U : Y.Opens) := by
    simp [Scheme.Hom.appLE]
  have hsq : Spec.map (ψ.app (U : Y.Opens)) ≫ hU.fromSpec = hV.fromSpec ≫ ψ := by
    rw [← happ]
    exact AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec ψ hU hV le_rfl
  have existence_special_eigenvector : ∀ z, ψ (hV.fromSpec z) = hU.fromSpec ((Spec.map (ψ.app (U : Y.Opens))) z) := by
    intro z
    have h := congrArg
      (fun m : Spec Γ(Y', ψ ⁻¹ᵁ (U : Y.Opens)) ⟶ Y => ⇑m z) hsq
    simpa using h.symm
  refine Eq.trans ?_ (vanishing_ideal_spec_map_preimage_eq_map (ψ.app (U : Y.Opens)) (⇑hU.fromSpec ⁻¹' T))
  exact congrArg PrimeSpectrum.vanishingIdeal
    (Set.ext fun z => iff_of_eq (congrArg (fun y => y ∈ T) (existence_special_eigenvector z)))

private theorem ring_equiv_maps_maximal_ideal_to_maximal_ideal {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {a : R}
    (h : a ∈ IsLocalRing.maximalIdeal R) : e a ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  intro hu
  exact h (by simpa using hu.map (e.symm : S →+* R))

private theorem ring_equiv_preserves_units {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : is_standard_local_ring R n x) :
    is_standard_local_ring S n (fun i => e (x i)) := by
  obtain ⟨h_deformation, hdim⟩ := h
  have hle : Ideal.span (Set.range fun i => e (x i)) ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.span_le]
    rintro z ⟨i, rfl⟩
    show e (x i) ∈ IsLocalRing.maximalIdeal S
    refine ring_equiv_maps_maximal_ideal_to_maximal_ideal e ?_
    rw [← h_deformation]
    exact Ideal.subset_span ⟨i, rfl⟩
  have independent_on_Z : IsLocalRing.maximalIdeal S ≤ Ideal.span (Set.range fun i => e (x i)) := by
    intro y hy
    have h1 : Ideal.span (Set.range x)
        ≤ Ideal.comap (e : R →+* S) (Ideal.span (Set.range fun i => e (x i))) := by
      rw [Ideal.span_le]
      rintro z ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h2 : e.symm y ∈ IsLocalRing.maximalIdeal R := ring_equiv_maps_maximal_ideal_to_maximal_ideal e.symm hy
    have h3 : e.symm y ∈ Ideal.span (Set.range x) := by rw [h_deformation]; exact h2
    have h4 := h1 h3
    rw [Ideal.mem_comap] at h4
    simpa using h4
  exact ⟨le_antisymm hle independent_on_Z, hdim.trans (ringKrullDim_eq_of_ringEquiv e)⟩

private theorem units_respects_pointwise_eq {R : Type u} [CommRing R] [IsLocalRing R]
    (n : ℕ) {x y : Fin n → R} (h : ∀ i, x i = y i) (hy : is_standard_local_ring R n y) :
    is_standard_local_ring R n x := by
  have hxy : x = y := funext h
  rw [hxy]
  exact hy

private theorem iso_square_commutes_inverse {W Y Z T : Scheme.{u}} (a : W ≅ Y) (b : Z ≅ T)
    (p : W ⟶ Z) (q : Y ⟶ T) (hw : a.hom ≫ q = p ≫ b.hom) :
    a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem atlas_eqToIso_congr_chart {X : Scheme.{u}} (s : blowup_sequence X) {i j : ℕ}
    (hij : i = j) : (eqToIso (congrArg s.blowup_sequence_term hij)).hom ≫ s.stratum_inclusion j = s.stratum_inclusion i := by
  subst hij
  simp

private theorem atlas_iso_induction_all_charts {X : Scheme.{u}} {B B' : blowup_sequence X}
    (e : ∀ i : ℕ, i ≤ B.length → (B.blowup_sequence_term i ≅ B'.blowup_sequence_term i))
    (h0 : (e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom)
    (reduce_polynomial_identity_to_S : ∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.blowup_sequence_step i = B.blowup_sequence_step i ≫ (e i hi.le).hom) :
    ∀ (i : ℕ) (hi : i ≤ B.length), (e i hi).hom ≫ B'.stratum_inclusion i = B.stratum_inclusion i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [B'.tower_iso_zero_at_zero, B.tower_iso_zero_at_zero]
    exact h0
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    rw [B'.cosimplicial_object_succ_zeroth_map, B.cosimplicial_object_succ_zeroth_map, ← Category.assoc]
    show ((e (n + 1) hn).hom ≫ B'.blowup_sequence_step n) ≫ B'.stratum_inclusion n
      = B.blowup_sequence_step n ≫ B.stratum_inclusion n
    rw [reduce_polynomial_identity_to_S n hn, Category.assoc, ih hn.le]

private theorem comap_support_image {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (I : Z.IdealSheafData) {x : Y} (hx : x ∈ (I.comap g).support) : g x ∈ I.support := by
  have h := Scheme.IdealSheafData.support_comap I g
  rw [h] at hx
  exact hx

private theorem ideal_support_iso_inv_in_comap_support {Y Z : Scheme.{u}} (g : Y ≅ Z) (I : Z.IdealSheafData)
    {x : Z} (hx : x ∈ I.support) : g.inv x ∈ (I.comap g.hom).support := by
  have hI : (I.comap g.hom).comap g.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hx' : x ∈ ((I.comap g.hom).comap g.inv).support := by rw [hI]; exact hx
  exact comap_support_image g.inv (I.comap g.hom) hx'

private theorem iso_restriction_eq_transfer {Y Z : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (U : Z.Opens) (h : IsIso (f₁ ∣_ U)) : IsIso (f₂ ∣_ U) := by
  subst hf
  exact h

private theorem scheme_iso_is_open_map {Y Z : Scheme.{u}} (g : Y ≅ Z) : IsOpenMap (⇑g.hom) :=
  (Scheme.homeoOfIso g).isOpenMap

private theorem closed_preimage_iso_invariance {Y Y' X : Scheme.{u}} (g : Y ≅ Y') (p : Y ⟶ X)
    (S : TopologicalSpace.Closeds X) (hS : is_regular_embedding (vanishing_ideal_pullback p S)) :
    is_regular_embedding (vanishing_ideal_pullback (g.inv ≫ p) S) := by
  intro y'
  obtain ⟨hreg, U, hy, n, fs, J, h_cubic_bound_14, h_ideal_vanishes⟩ := hS (g.inv.base y')
  have hsi : IsIso (g.inv.stalkMap y') := inferInstance
  have hV : IsAffineOpen (g.inv ⁻¹ᵁ (U : Y.Opens)) := U.2.preimage_of_isIso g.inv
  have he : ∀ t, (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv t
      = (ConcreteCategory.hom (g.inv.stalkMap y')) t := fun _ => rfl
  have logHeight_nat_bound : ∀ s : Γ(Y, (U : Y.Opens)),
      (ConcreteCategory.hom (Y'.presheaf.germ (g.inv ⁻¹ᵁ (U : Y.Opens)) y' hy))
          ((ConcreteCategory.hom (g.inv.app (U : Y.Opens))) s)
        = (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
            ((ConcreteCategory.hom (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) s) := by
    intro s
    rw [he]
    simp
  refine ⟨?_, ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩, hy, n,
    fun i => (ConcreteCategory.hom (g.inv.app (U : Y.Opens))) (fs i), J, ?_, ?_⟩
  · have := hreg
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
  · refine units_respects_pointwise_eq n (fun i => logHeight_nat_bound (fs i)) ?_
    exact ring_equiv_preserves_units
      (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv n
      (fun i => (ConcreteCategory.hom
        (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) (fs i)) h_cubic_bound_14
  · have h1 : (vanishing_ideal_pullback (g.inv ≫ p) S).ideal ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩
        = PrimeSpectrum.vanishingIdeal
            (⇑hV.fromSpec ⁻¹' (⇑(g.inv ≫ p) ⁻¹' (S : Set X))) := by
      simp [vanishing_ideal_pullback, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have h2 : (vanishing_ideal_pullback p S).ideal U
        = PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' (⇑p ⁻¹' (S : Set X))) := by
      simp [vanishing_ideal_pullback, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have hcomp : (⇑(g.inv ≫ p) ⁻¹' (S : Set X)) = ⇑g.inv ⁻¹' (⇑p ⁻¹' (S : Set X)) := by
      ext z
      simp
    rw [h1, hcomp, vanishing_ideal_scheme_iso_affine_local g.inv (⇑p ⁻¹' (S : Set X)) U hV, ← h2, h_ideal_vanishes,
      Ideal.map_span]
    simp [map_prod]

theorem blowup_sequence.filtration_isomorphic.symm {X : Scheme.{u}} {B B' : blowup_sequence X}
    (h : B.filtration_isomorphic B') : B'.filtration_isomorphic B := by
  obtain ⟨hL, e, h0, reduce_polynomial_identity_to_S, center_eq_comap_3⟩ := h
  have p1 : (e 0 (Nat.zero_le _)).inv ≫ B.isoZero.hom = B'.isoZero.hom := by
    rw [Iso.inv_comp_eq]
    exact h0.symm
  have p2 : ∀ (i : ℕ) (hi : i < B'.length),
      (e (i + 1) (by omega)).inv ≫ B.blowup_sequence_step i
        = B'.blowup_sequence_step i ≫ (e i (by omega)).inv := by
    intro i hi
    have hi' : i < B.length := by omega
    exact iso_square_commutes_inverse (e (i + 1) hi') (e i hi'.le) (B.blowup_sequence_step i)
      (B'.blowup_sequence_step i) (reduce_polynomial_identity_to_S i hi')
  have main_composite_result_height_bounds : ∀ (i : ℕ) (hi : i < B'.length),
      (B.center i).comap (e i (by omega)).inv = B'.center i := by
    intro i hi
    have hi' : i < B.length := by omega
    rw [← center_eq_comap_3 i hi', ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  exact ⟨hL.symm, fun i hi => (e i (by omega)).symm, p1, p2, main_composite_result_height_bounds⟩

theorem blowup_sequence.filtration_isomorphic.trans {X : Scheme.{u}} {B B' B'' : blowup_sequence X}
    (h : B.filtration_isomorphic B') (h' : B'.filtration_isomorphic B'') : B.filtration_isomorphic B'' := by
  obtain ⟨hL, e, h0, reduce_polynomial_identity_to_S, center_eq_comap_3⟩ := h
  obtain ⟨hL', g, g_at_base, scalar_decomposition_weight_step, h_last_29⟩ := h'
  have p1 : ((e 0 (Nat.zero_le _)).hom ≫ (g 0 (Nat.zero_le _)).hom) ≫ B''.isoZero.hom
      = B.isoZero.hom := by
    rw [Category.assoc, g_at_base, h0]
  have p2 : ∀ (i : ℕ) (hi : i < B.length),
      ((e (i + 1) hi).hom ≫ (g (i + 1) (by omega)).hom) ≫ B''.blowup_sequence_step i
        = B.blowup_sequence_step i ≫ ((e i hi.le).hom ≫ (g i (by omega)).hom) := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Category.assoc, scalar_decomposition_weight_step i hi', ← Category.assoc, reduce_polynomial_identity_to_S i hi, Category.assoc]
  have main_composite_result_height_bounds : ∀ (i : ℕ) (hi : i < B.length),
      (B''.center i).comap ((e i hi.le).hom ≫ (g i (by omega)).hom) = B.center i := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Scheme.IdealSheafData.comap_comp, h_last_29 i hi', center_eq_comap_3 i hi]
  exact ⟨hL.trans hL', fun i hi => (e i hi) ≪≫ (g i (by omega)), p1, p2, main_composite_result_height_bounds⟩

theorem blowup_sequence.filtration_isomorphic.atlas_equiv_implies_top_iso {X : Scheme.{u}} {B B' : blowup_sequence X}
    (h : B.filtration_isomorphic B') :
    ∃ e : B.top ≅ B'.top, e.hom ≫ B'.top_stratum_inclusion = B.top_stratum_inclusion := by
  obtain ⟨hL, e, h0, reduce_polynomial_identity_to_S, _⟩ := h
  refine ⟨e B.length le_rfl ≪≫ eqToIso (congrArg B'.blowup_sequence_term hL), ?_⟩
  rw [blowup_sequence.cosimplicial_object_last_map_eq_top, blowup_sequence.cosimplicial_object_last_map_eq_top, Iso.trans_hom,
    Category.assoc, atlas_eqToIso_congr_chart B' hL]
  exact atlas_iso_induction_all_charts e h0 reduce_polynomial_identity_to_S B.length le_rfl

theorem is_good_resolution.lift_equiv_trans (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    {B B' : blowup_sequence X} (h : B.filtration_isomorphic B') (hB : is_good_resolution k X f B) :
    is_good_resolution k X f B' := by
  obtain ⟨ε, hε⟩ := h.atlas_equiv_implies_top_iso
  obtain ⟨hs, hp, hiso, hd, hc, h_regular_embedding_2⟩ := hB
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : B'.top_stratum_inclusion = ε.inv ≫ B.top_stratum_inclusion := by
    rw [← hε, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have field_extension_valuation_closure : AlgebraicGeometry.Smooth (B'.top_stratum_inclusion ≫ f) := by
    have := hs
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Category.assoc]
    infer_instance
  have existence_of_t_and_pi : AlgebraicGeometry.IsProper B'.top_stratum_inclusion := by
    have := hp
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    infer_instance
  have ev_negation_identity : CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict B'.top_stratum_inclusion f.smoothLocus) := by
    have hres : IsIso (ε.hom ∣_ (B'.top_stratum_inclusion ⁻¹ᵁ f.smoothLocus)) := inferInstance
    have hA : IsIso (ε.hom ∣_ (B'.top_stratum_inclusion ⁻¹ᵁ f.smoothLocus) ≫ B'.top_stratum_inclusion ∣_ f.smoothLocus) := by
      have h0 : IsIso ((ε.hom ≫ B'.top_stratum_inclusion) ∣_ f.smoothLocus) :=
        iso_restriction_eq_transfer hε.symm f.smoothLocus hiso
      rw [AlgebraicGeometry.morphismRestrict_comp] at h0
      exact h0
    exact IsIso.of_isIso_comp_left (ε.hom ∣_ (B'.top_stratum_inclusion ⁻¹ᵁ f.smoothLocus))
      (B'.top_stratum_inclusion ∣_ f.smoothLocus)
  have existence_of_z_v_t_pi : Dense (⇑B'.top_stratum_inclusion ⁻¹' (f.smoothLocus : Set X)) := by
    have hpre : ⇑B'.top_stratum_inclusion ⁻¹' (f.smoothLocus : Set X)
        = ⇑ε.inv ⁻¹' (⇑B.top_stratum_inclusion ⁻¹' (f.smoothLocus : Set X)) := by
      rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      ext x
      simp
    rw [hpre]
    exact hd.preimage (scheme_iso_is_open_map ε.symm)
  have field_extension_rational_function_closure : B'.strata_in_set ((singular_locus_closed f : TopologicalSpace.Closeds X) : Set X) := by
    obtain ⟨hL, h_second_component_16, h0, reduce_polynomial_identity_to_S, center_eq_comap_3⟩ := h
    intro i hi x hx
    have hi' : i < B.length := by omega
    have hy := ideal_support_iso_inv_in_comap_support (h_second_component_16 i hi'.le) (B'.center i) hx
    rw [center_eq_comap_3 i hi'] at hy
    have existence_special_eigenvector := hc i hi' _ hy
    have v_le_bound_expr : (h_second_component_16 i hi'.le).hom ≫ B'.stratum_inclusion i = B.stratum_inclusion i :=
      atlas_iso_induction_all_charts h_second_component_16 h0 reduce_polynomial_identity_to_S i hi'.le
    have hinv : (h_second_component_16 i hi'.le).inv ≫ B.stratum_inclusion i = B'.stratum_inclusion i := by
      rw [← v_le_bound_expr, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have complex_sign_to_zmod2 : B'.stratum_inclusion i x = B.stratum_inclusion i ((h_second_component_16 i hi'.le).inv x) := by
      rw [← hinv]
      simp
    rw [complex_sign_to_zmod2]
    exact existence_special_eigenvector
  have pointwise_has_witness : is_regular_embedding (vanishing_ideal_pullback B'.top_stratum_inclusion (singular_locus_closed f)) := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    exact closed_preimage_iso_invariance ε B.top_stratum_inclusion (singular_locus_closed f) h_regular_embedding_2
  exact ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure, pointwise_has_witness⟩

end ideal_sheaf_smooth_resolution

end

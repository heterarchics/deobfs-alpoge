import Mathlib
import Background.blowup_scheme_morphism
import Background.ideal_sheaf_spec
import Background.rees_algebra_graded
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

universe u

def spec_section_ring_hom {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) : A →+* ↥Γ(W, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom

theorem spec_section_ring_hom_unfold {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (r : A) :
    spec_section_ring_hom g V r =
      (g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) := rfl

theorem spec_section_compat_restriction {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) {V V' : W.Opens} (hV : V' ≤ V) (r : A) :
    spec_section_ring_hom g V' r =
      (W.presheaf.map (homOfLE hV).op).hom (spec_section_ring_hom g V r) := by
  have is_unit_preserved_under_ring_map : W.presheaf.map
        (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
      = W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op ≫
        W.presheaf.map (homOfLE hV).op :=
    W.presheaf.map_comp
      (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op
      (homOfLE hV).op
  have key : g.appLE ⊤ V' (le_top.trans (Scheme.Hom.preimage_top g).ge) =
      g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge) ≫
        W.presheaf.map (homOfLE hV).op := by
    show g.app ⊤ ≫ W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
        = (g.app ⊤ ≫ W.presheaf.map
            (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op) ≫
          W.presheaf.map (homOfLE hV).op
    rw [Category.assoc, ← is_unit_preserved_under_ring_map]
  exact congrArg
    (fun φ : Γ(Spec (CommRingCat.of A), (⊤ : (Spec (CommRingCat.of A)).Opens)) ⟶ Γ(W, V') =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r)) key

theorem comap_ideal_map_spec_hom {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of R)) (V : W.affineOpens) :
    ((ideal_sheaf_data_of_ideal I).comap g).ideal V = Ideal.map (spec_section_ring_hom g (V : W.Opens)) I := by
  have h1 := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (ideal_sheaf_data_of_ideal I) g
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ V
      (le_top.trans (Scheme.Hom.preimage_top g).ge)
  rw [ideal_sheaf_data_ideal_on_top, Ideal.map_map] at h1
  exact h1

private theorem localization_mk_pow_one {A : Type u} [CommRing A] (S : Submonoid A) (x : A)
    (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

private theorem val_eq_localization_mk {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (away_localization_ring_hom I a r).val =
      Localization.mk ((rees_algebra_degree_zero_ring_equiv I r : ↥(reesAlgebra_degree_component I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (rees_algebra_of_ideal_elem I a))) := by
  rw [away_localization_ring_hom_eval]
  rfl

theorem away_elem_has_denominator_form {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :
    ∃ (n : ℕ) (r : R), z * away_localization_ring_hom I a (a : R) ^ n = away_localization_ring_hom I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (mem_degree_component_iff_monomial I z.deg z.num).mp z.num_mem_deg
  have h_den_poly : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [rees_algebra_of_ideal_elem_coe, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((rees_algebra_degree_zero_ring_equiv I (a : R) : ↥(reesAlgebra_degree_component I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((rees_algebra_degree_zero_ring_equiv I s : ↥(reesAlgebra_degree_component I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, h_den_poly, hik, rees_algebra_ring_equiv_to_polynomial, rees_algebra_ring_equiv_to_polynomial,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, val_eq_localization_mk, localization_mk_pow_one, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (mem_degree_component_iff_coeff I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [h_den_poly] at h0
      simpa using h0
    have h_denom_witness : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [h_den_poly, hak]
      simp
    have zero_in_s : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (rees_algebra_of_ideal_elem I a) := ⟨k, hk.trans h_denom_witness⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, val_eq_localization_mk, localization_mk_pow_one, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, zero_in_s⟩, by simp [h_denom_witness]⟩

def scheme_mor_away_ring_hom {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ proj_scheme_of_ideal I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_away_open_immersion I b ''ᵁ ⊤)) :
    HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I b) →+* ↥Γ(W, V) :=
  ((away_localization_iso_to_section I b).hom ≫ h.appLE (blowup_away_open_immersion I b ''ᵁ ⊤) V hV).hom

theorem scheme_mor_away_ring_hom_eval {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ proj_scheme_of_ideal I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_away_open_immersion I b ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I b)) :
    scheme_mor_away_ring_hom I h b V hV z =
      (h.appLE (blowup_away_open_immersion I b ''ᵁ ⊤) V hV).hom ((away_localization_iso_to_section I b).hom.hom z) :=
  rfl

theorem scheme_mor_away_ring_hom_on_mk {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ proj_scheme_of_ideal I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_away_open_immersion I b ''ᵁ ⊤)) (r : R) :
    scheme_mor_away_ring_hom I h b V hV (away_localization_ring_hom I b r) =
      spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) V r := by
  have key : CommRingCat.ofHom (away_localization_ring_hom I b) ≫ ((away_localization_iso_to_section I b).hom ≫
        h.appLE (blowup_away_open_immersion I b ''ᵁ ⊤) V hV)
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (h ≫ blowup_to_spec_2.blowup_to_spec I).appLE ⊤ V
          (le_top.trans (Scheme.Hom.preimage_top (h ≫ blowup_to_spec_2.blowup_to_spec I)).ge) := by
    rw [← Category.assoc, comm_ring_hom_composition_identity, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : CommRingCat.of R ⟶ Γ(W, V) => φ.hom r) key

theorem blowup_ideal_on_affine_open {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ proj_scheme_of_ideal I) (a : ↥I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤)) :
    ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal V =
      Ideal.span
        {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)} := by
  have hfac : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens)
      = RingHom.comp (scheme_mor_away_ring_hom I h a (V : W.Opens) hV) (away_localization_ring_hom I a) := by
    ext r
    exact (scheme_mor_away_ring_hom_on_mk I h a (V : W.Opens) hV r).symm
  have h2 : Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens)) I
      = Ideal.span
          {scheme_mor_away_ring_hom I h a (V : W.Opens) hV (away_localization_ring_hom I a (a : R))} := by
    rw [hfac, ← Ideal.map_map, ideal_map_is_span_of_image I a, Ideal.map_span, Set.image_singleton]
  rw [comap_ideal_map_spec_hom I (h ≫ blowup_to_spec_2.blowup_to_spec I) V, h2,
    scheme_mor_away_ring_hom_on_mk I h a (V : W.Opens) hV (a : R)]

private theorem span_eq_nonzero_divisor {B : Type u} [CommRing B] {s t : B}
    (hs : s ∈ nonZeroDivisors B)
    (hst : Ideal.span ({s} : Set B) = Ideal.span ({t} : Set B)) :
    t ∈ nonZeroDivisors B := by
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := mem_nonZeroDivisors_iff.mp hs
  have h1 : t ∈ Ideal.span ({s} : Set B) := by
    rw [hst]; exact Ideal.mem_span_singleton_self t
  have h2 : s ∈ Ideal.span ({t} : Set B) := by
    rw [← hst]; exact Ideal.mem_span_singleton_self s
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨v, frame_derivative_formula⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 : v * (u * s) = s := by rw [hu, frame_derivative_formula]
  have hss : s * (1 - v * u) = 0 := by linear_combination -h3
  have h4 : (1 : B) - v * u = 0 := hs1 _ hss
  have hvu : v * u = 1 := by linear_combination -h4
  have key : ∀ y : B, t * y = 0 → y = 0 := by
    intro y hy
    have h5 : s * (u * y) = 0 := by linear_combination hy + y * hu
    have reduction_coordinate_height_dichotomy : u * y = 0 := hs1 _ h5
    linear_combination v * reduction_coordinate_height_dichotomy - y * hvu
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

private theorem ideal_map_restricts_along_open_inclusion {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) {V V' : W.Opens} (hV : V' ≤ V) :
    Ideal.map (spec_section_ring_hom g V') I
      = Ideal.map (W.presheaf.map (homOfLE hV).op).hom (Ideal.map (spec_section_ring_hom g V) I) := by
  have e : (W.presheaf.map (homOfLE hV).op).hom.comp (spec_section_ring_hom g V) = spec_section_ring_hom g V' :=
    RingHom.ext fun x => (spec_section_compat_restriction g hV x).symm
  rw [Ideal.map_map, e]

private theorem blown_up_point_in_some_D {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(proj_scheme_of_ideal I)) :
    ∃ c : ↥I, p ∈ (blowup_away_open_immersion I c).opensRange := by
  have hcov : (⨆ c : ↥I, (blowup_away_open_immersion I c).opensRange) = ⊤ := by
    simp only [blowup_away_opens_range]
    exact blowup_basic_opens_cover I
  have hp : p ∈ (⨆ c : ↥I, (blowup_away_open_immersion I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp

private theorem nonzero_divisor_restriction_to_basic_open {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs

private theorem isLocalizationElem_eq {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (rees_algebra_of_ideal_elem_degree_one I c) (rees_algebra_of_ideal_elem_degree_one I a)
      = transition_fraction I c a := by
  apply HomogeneousLocalization.val_injective
  rw [transition_fraction_unfold]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]

private theorem preimage_basic_open_eq_away_basic_open {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c)) :
    blowup_away_open_immersion I c ⁻¹ᵁ
        ((proj_scheme_of_ideal I).basicOpen ((away_localization_iso_to_section I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c)))).Opens)
      ≤ blowup_away_open_immersion I c ⁻¹ᵁ (blowup_away_open_immersion I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (blowup_away_open_immersion I c).appLE (blowup_away_open_immersion I c ''ᵁ ⊤) ⊤ e
      = ((blowup_away_open_immersion I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((blowup_away_open_immersion I c).appIso ⊤).hom).hom ((away_localization_iso_to_section I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c)))).inv.hom z := by
    rw [hom_element_level_factorization]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c)))).inv.hom z))
      ((blowup_away_open_immersion I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c)))).basicOpen
        (((blowup_away_open_immersion I c).appLE (blowup_away_open_immersion I c ''ᵁ ⊤) ⊤ e).hom
          ((away_localization_iso_to_section I c).hom.hom z))
      = ⊤ ⊓ blowup_away_open_immersion I c ⁻¹ᵁ
          ((proj_scheme_of_ideal I).basicOpen ((away_localization_iso_to_section I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (blowup_away_open_immersion I c) ⊤ (blowup_away_open_immersion I c ''ᵁ ⊤) e
      ((away_localization_iso_to_section I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm

private theorem basic_open_le_opens_range {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (proj_scheme_of_ideal I).basicOpen ((away_localization_iso_to_section I c).hom.hom (transition_fraction I c a))
      ≤ (blowup_away_open_immersion I a).opensRange := by
  have hpre : blowup_away_open_immersion I c ⁻¹ᵁ (blowup_away_open_immersion I a).opensRange
      = PrimeSpectrum.basicOpen (transition_fraction I c a) := by
    rw [blowup_away_opens_range, blowup_away_open_immersion_unfold, ← isLocalizationElem_eq I c a]
    exact Proj.awayι_preimage_basicOpen (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem_degree_one I c) Nat.one_pos
      (rees_algebra_of_ideal_elem_degree_one I a) Nat.one_pos
  intro p hp
  have hsub : (proj_scheme_of_ideal I).basicOpen ((away_localization_iso_to_section I c).hom.hom (transition_fraction I c a))
      ≤ blowup_away_open_immersion I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have norm_inv_two_rat_le_one : q ∈ blowup_away_open_immersion I c ⁻¹ᵁ
      ((proj_scheme_of_ideal I).basicOpen ((away_localization_iso_to_section I c).hom.hom (transition_fraction I c a))) := hp
  rw [preimage_basic_open_eq_away_basic_open, ← hpre] at norm_inv_two_rat_le_one
  rw [← hq]
  exact norm_inv_two_rat_le_one

private theorem basic_open_of_scheme_mor_away {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ proj_scheme_of_ideal I) (c : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_away_open_immersion I c ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I c)) :
    W.basicOpen (scheme_mor_away_ring_hom I h c V hV z)
      = V ⊓ h ⁻¹ᵁ ((proj_scheme_of_ideal I).basicOpen ((away_localization_iso_to_section I c).hom.hom z)) := by
  rw [scheme_mor_away_ring_hom_eval]
  exact Scheme.basicOpen_appLE h V (blowup_away_open_immersion I c ''ᵁ ⊤) hV
    ((away_localization_iso_to_section I c).hom.hom z)

private theorem base_point_in_opens_range_from_basic_open {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ proj_scheme_of_ideal I) (c a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_away_open_immersion I c ''ᵁ ⊤)) {w : ↥W}
    (hw : w ∈ W.basicOpen (scheme_mor_away_ring_hom I h c V hV (transition_fraction I c a))) :
    h.base w ∈ (blowup_away_open_immersion I a).opensRange := by
  rw [basic_open_of_scheme_mor_away I h c V hV (transition_fraction I c a)] at hw
  have exists_lift_with_decomposition : h.base w ∈
      (proj_scheme_of_ideal I).basicOpen ((away_localization_iso_to_section I c).hom.hom (transition_fraction I c a)) := hw.2
  exact basic_open_le_opens_range I c a exists_lift_with_decomposition

theorem base_point_in_opens_range_from_ideal_condition {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ proj_scheme_of_ideal I)
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)))
    (w : ↥W) (a : ↥I)
    (hex : ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
      ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal V =
        Ideal.span
          {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)}) :
    h.base w ∈ (blowup_away_open_immersion I a).opensRange := by
  obtain ⟨V, hwV, h_weight_bound_15⟩ := hex
  obtain ⟨c, hc⟩ := blown_up_point_in_some_D I (h.base w)
  obtain ⟨h_decomposition_5, g, h_intro_91, term_cwagak, h_last_component_20⟩ := h_locally_principal_4 w
  have h_w_in_open : w ∈ ((V : W.Opens) ⊓ h ⁻¹ᵁ (blowup_away_open_immersion I c ''ᵁ ⊤) : W.Opens) := by
    refine ⟨hwV, ?_⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hc
  obtain ⟨r, r_le_bound, hwr⟩ := h_decomposition_5.2.exists_basicOpen_le
    (⟨w, h_w_in_open⟩ : ↥((V : W.Opens) ⊓ h ⁻¹ᵁ (blowup_away_open_immersion I c ''ᵁ ⊤) : W.Opens)) h_intro_91
  have basic_open_is_affine : IsAffineOpen (W.basicOpen r) := h_decomposition_5.2.basicOpen r
  have h_exp_v_ge_one : W.basicOpen r ≤ (V : W.Opens) := le_trans r_le_bound inf_le_left
  have hVc : W.basicOpen r ≤ h ⁻¹ᵁ (blowup_away_open_immersion I c ''ᵁ ⊤) := le_trans r_le_bound inf_le_right
  have hVU : W.basicOpen r ≤ (h_decomposition_5 : W.Opens) := W.basicOpen_le r
  have ext_2 : Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r)) I
      = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r) (c : R)} := by
    have e1 := comap_ideal_map_spec_hom I (h ≫ blowup_to_spec_2.blowup_to_spec I)
      (⟨W.basicOpen r, basic_open_is_affine⟩ : W.affineOpens)
    have e2 := blowup_ideal_on_affine_open I h c
      (⟨W.basicOpen r, basic_open_is_affine⟩ : W.affineOpens) hVc
    exact e1.symm.trans e2
  have h_height_valuation : Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r)) I
      = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r) (a : R)} := by
    have e1 : Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens)) I
        = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)} :=
      (comap_ideal_map_spec_hom I (h ≫ blowup_to_spec_2.blowup_to_spec I) V).symm.trans h_weight_bound_15
    rw [ideal_map_restricts_along_open_inclusion I (h ≫ blowup_to_spec_2.blowup_to_spec I) h_exp_v_ge_one, e1, Ideal.map_span,
      Set.image_singleton, ← spec_section_compat_restriction (h ≫ blowup_to_spec_2.blowup_to_spec I) h_exp_v_ge_one (a : R)]
  have coord_projection_conv : Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r)) I
      = Ideal.span {(W.presheaf.map (homOfLE hVU).op).hom g} := by
    have e1 : Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (h_decomposition_5 : W.Opens)) I
        = Ideal.span {g} :=
      (comap_ideal_map_spec_hom I (h ≫ blowup_to_spec_2.blowup_to_spec I) h_decomposition_5).symm.trans h_last_component_20
    rw [ideal_map_restricts_along_open_inclusion I (h ≫ blowup_to_spec_2.blowup_to_spec I) hVU, e1, Ideal.map_span,
      Set.image_singleton]
  have h_spec_section_3 : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r) (c : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) :=
    span_eq_nonzero_divisor (nonzero_divisor_restriction_to_basic_open h_decomposition_5.2 r term_cwagak hVU)
      (coord_projection_conv.symm.trans ext_2)
  have v_le_bound_expr : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r) (a : R)
      = scheme_mor_away_ring_hom I h c (W.basicOpen r) hVc (transition_fraction I c a) *
        spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r) (c : R) := by
    rw [← scheme_mor_away_ring_hom_on_mk I h c (W.basicOpen r) hVc (a : R),
      ← scheme_mor_away_ring_hom_on_mk I h c (W.basicOpen r) hVc (c : R), ← map_mul,
      ring_hom_b_equals_transition_times_a I c a]
  have h_not_mem_2 : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r) (c : R)
      ∈ Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r) (a : R)} := by
    rw [← h_height_valuation]
    exact Ideal.mem_map_of_mem _ c.2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h_not_mem_2
  have hnz := mem_nonZeroDivisors_iff.mp h_spec_section_3
  have h1 : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen r) (c : R) *
      (1 - d * scheme_mor_away_ring_hom I h c (W.basicOpen r) hVc (transition_fraction I c a)) = 0 := by
    linear_combination -hd + d * v_le_bound_expr
  have h2 : (1 : ↥Γ(W, W.basicOpen r)) -
      d * scheme_mor_away_ring_hom I h c (W.basicOpen r) hVc (transition_fraction I c a) = 0 := hnz.1 _ h1
  have hunit : IsUnit (scheme_mor_away_ring_hom I h c (W.basicOpen r) hVc (transition_fraction I c a)) :=
    ⟨⟨scheme_mor_away_ring_hom I h c (W.basicOpen r) hVc (transition_fraction I c a), d,
      by linear_combination -h2, by linear_combination -h2⟩, rfl⟩
  have hmem : w ∈ W.basicOpen (scheme_mor_away_ring_hom I h c (W.basicOpen r) hVc (transition_fraction I c a)) := by
    rw [W.basicOpen_of_isUnit hunit]
    exact hwr
  exact base_point_in_opens_range_from_basic_open I h c a (W.basicOpen r) hVc hmem

private theorem mem_preimage_basic_open_iff {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ proj_scheme_of_ideal I)
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)))
    (a : ↥I) (w : ↥W) :
    w ∈ h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤) ↔
      ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
        ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal V =
          Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)} := by
  constructor
  · intro hw
    have hw' : w ∈ ((h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤) : W.Opens) : Set ↥W) := hw
    obtain ⟨v, frame_derivative_formula, hwV, h_approx_bound_11⟩ :=
      (W.isBasis_affineOpens).exists_subset_of_mem_open hw'
        (TopologicalSpace.Opens.isOpen (h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤)))
    obtain ⟨V, hs_witness, rfl⟩ := frame_derivative_formula
    have hle : ((⟨V, hs_witness⟩ : W.affineOpens) : W.Opens)
        ≤ h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤) := SetLike.coe_subset_coe.mp h_approx_bound_11
    exact ⟨⟨V, hs_witness⟩, hwV, blowup_ideal_on_affine_open I h a ⟨V, hs_witness⟩ hle⟩
  · intro hex
    have hmem := base_point_in_opens_range_from_ideal_condition I h h_locally_principal_4 w a hex
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hmem

theorem preimage_basic_open_dep_on_underlying_map {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ proj_scheme_of_ideal I)
    (he : h₁ ≫ blowup_to_spec_2.blowup_to_spec I = h₂ ≫ blowup_to_spec_2.blowup_to_spec I)
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (h₁ ≫ blowup_to_spec_2.blowup_to_spec I)))
    (a : ↥I) :
    h₁ ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤) = h₂ ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤) := by
  have h_lpi_comap : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (h₂ ≫ blowup_to_spec_2.blowup_to_spec I)) := by
    rw [← he]
    exact h_locally_principal_4
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro w
  have e1 := mem_preimage_basic_open_iff I h₁ h_locally_principal_4 a w
  have e2 := mem_preimage_basic_open_iff I h₂ h_lpi_comap a w
  rw [he] at e1
  exact e1.trans e2.symm

theorem exists_affine_open_with_nonzero_divisor {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ proj_scheme_of_ideal I)
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)))
    (w : ↥W) :
    ∃ (a : ↥I) (V : W.affineOpens), w ∈ (V : W.Opens) ∧
      (V : W.Opens) ≤ h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤) ∧
      spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R) ∈
        nonZeroDivisors ↥Γ(W, (V : W.Opens)) := by
  obtain ⟨a, ha⟩ := blown_up_point_in_some_D I (h.base w)
  have w_in_preimage : w ∈ h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤) := by
    have h1 := ha
    rw [← Scheme.Hom.image_top_eq_opensRange (blowup_away_open_immersion I a)] at h1
    exact h1
  obtain ⟨U, c, h_intro_91, h_spec_section_3, h_ideal_vanishes⟩ := h_locally_principal_4 w
  have h_affine_open_5 : IsAffineOpen (U : W.Opens) := U.2
  obtain ⟨t, h_div_le_self_2, hwt⟩ :=
    h_affine_open_5.exists_basicOpen_le (V := h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤)) ⟨w, w_in_preimage⟩ h_intro_91
  have action_le_m : w ∈ W.basicOpen t := hwt
  have : IsLocalization.Away t ↥Γ(W, W.basicOpen t) := h_affine_open_5.isLocalization_basicOpen t
  have hres : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen t)
      = RingHom.comp (algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)))
          (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (U : W.Opens)) := by
    ext r
    exact spec_section_compat_restriction (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen_le t) r
  have h_ideal_map_4 : Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (U : W.Opens)) I
      = Ideal.span {c} := by
    rw [← comap_ideal_map_spec_hom I (h ≫ blowup_to_spec_2.blowup_to_spec I) U]
    exact h_ideal_vanishes
  have h_degree_a_map : Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen t)) I
      = Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c} := by
    rw [hres, ← Ideal.map_map, h_ideal_map_4, Ideal.map_span, Set.image_singleton]
  have e1 : ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal
        ⟨W.basicOpen t, h_affine_open_5.basicOpen t⟩
      = Ideal.map (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen t)) I :=
    comap_ideal_map_spec_hom I (h ≫ blowup_to_spec_2.blowup_to_spec I) ⟨W.basicOpen t, h_affine_open_5.basicOpen t⟩
  have e2 : ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal
        ⟨W.basicOpen t, h_affine_open_5.basicOpen t⟩
      = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen t) (a : R)} :=
    blowup_ideal_on_affine_open I h a ⟨W.basicOpen t, h_affine_open_5.basicOpen t⟩ h_div_le_self_2
  have h_deformation : Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c}
      = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen t) (a : R)} :=
    h_degree_a_map.symm.trans (e1.symm.trans e2)
  have pair_in_set : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen t) (a : R)} := by
    rw [← h_deformation]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp pair_in_set
  have h_section_map : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers t)
      ↥Γ(W, W.basicOpen t) h_spec_section_3
  have spec_section_eq : d * spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen t) (a : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) := by
    rw [hd]
    exact h_section_map
  exact ⟨a, ⟨W.basicOpen t, h_affine_open_5.basicOpen t⟩, action_le_m, h_div_le_self_2,
    (mul_mem_nonZeroDivisors.mp spec_section_eq).2⟩

private theorem away_localization_power_relation {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ proj_scheme_of_ideal I) (a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) (n : ℕ) (r : R)
    (hnr : z * away_localization_ring_hom I a (a : R) ^ n = away_localization_ring_hom I a r) :
    scheme_mor_away_ring_hom I h a V hV z * spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) V (a : R) ^ n
      = spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) V r := by
  have house_pow_le_pow_house : scheme_mor_away_ring_hom I h a V hV (away_localization_ring_hom I a (a : R) ^ n)
      = scheme_mor_away_ring_hom I h a V hV (away_localization_ring_hom I a (a : R)) ^ n :=
    map_pow (scheme_mor_away_ring_hom I h a V hV) (away_localization_ring_hom I a (a : R)) n
  have h0 : scheme_mor_away_ring_hom I h a V hV (z * away_localization_ring_hom I a (a : R) ^ n)
      = scheme_mor_away_ring_hom I h a V hV (away_localization_ring_hom I a r) := by rw [hnr]
  rw [map_mul, house_pow_le_pow_house, scheme_mor_away_ring_hom_on_mk, scheme_mor_away_ring_hom_on_mk] at h0
  exact h0

private def open_cover_from_pointwise_affine_opens {W : Scheme.{u}} (span_of_evaluation_family : ↥W → W.Opens)
    (h_affine_open_4 : ∀ w : ↥W, IsAffineOpen (span_of_evaluation_family w)) (hmem : ∀ w : ↥W, w ∈ span_of_evaluation_family w) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ↥W (fun w => Spec Γ(W, span_of_evaluation_family w)) (fun w => (h_affine_open_4 w).fromSpec)
    (fun x => by
      have hx : x ∈ Set.range ((h_affine_open_4 x).fromSpec).base := by
        rw [(h_affine_open_4 x).range_fromSpec]
        exact hmem x
      obtain ⟨y, hy⟩ := hx
      exact ⟨x, y, hy⟩)
    (fun w => inferInstance)

private theorem fromSpec_morphisms_agree {R : Type u} [CommRing R] {I : Ideal R}
    {W : Scheme.{u}} (h₁ h₂ : W ⟶ proj_scheme_of_ideal I)
    (he : h₁ ≫ blowup_to_spec_2.blowup_to_spec I = h₂ ≫ blowup_to_spec_2.blowup_to_spec I)
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (h₁ ≫ blowup_to_spec_2.blowup_to_spec I)))
    (a : ↥I) (V : W.Opens) (h_affine_open_4 : IsAffineOpen V)
    (hle : V ≤ h₁ ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤))
    (hnzd : spec_section_ring_hom (h₁ ≫ blowup_to_spec_2.blowup_to_spec I) V (a : R) ∈
      nonZeroDivisors ↥Γ(W, V)) :
    h_affine_open_4.fromSpec ≫ h₁ = h_affine_open_4.fromSpec ≫ h₂ := by
  have hle₂ : V ≤ h₂ ⁻¹ᵁ (blowup_away_open_immersion I a ''ᵁ ⊤) := by
    rw [← preimage_basic_open_dep_on_underlying_map h₁ h₂ he h_locally_principal_4 a]
    exact hle
  have h_affine_open_2 : IsAffineOpen (blowup_away_open_immersion I a ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion (blowup_away_open_immersion I a)
  have hcp : scheme_mor_away_ring_hom I h₁ a V hle = scheme_mor_away_ring_hom I h₂ a V hle₂ := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, r, hnr⟩ := away_elem_has_denominator_form I a z
    have ceiling_quotient_formula := away_localization_power_relation I h₁ a V hle z n r hnr
    have degree_formula_local_embedding_approximation := away_localization_power_relation I h₂ a V hle₂ z n r hnr
    rw [← he] at degree_formula_local_embedding_approximation
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hnzd n)).mp (ceiling_quotient_formula.trans degree_formula_local_embedding_approximation.symm)
  have centralizer_adjoin_approx : (away_localization_iso_to_section I a).hom ≫ h₁.appLE (blowup_away_open_immersion I a ''ᵁ ⊤) V hle
      = (away_localization_iso_to_section I a).hom ≫ h₂.appLE (blowup_away_open_immersion I a ''ᵁ ⊤) V hle₂ :=
    CommRingCat.hom_ext hcp
  have happ : h₁.appLE (blowup_away_open_immersion I a ''ᵁ ⊤) V hle
      = h₂.appLE (blowup_away_open_immersion I a ''ᵁ ⊤) V hle₂ := by
    calc h₁.appLE (blowup_away_open_immersion I a ''ᵁ ⊤) V hle
        = (away_localization_iso_to_section I a).inv ≫ (away_localization_iso_to_section I a).hom ≫
            h₁.appLE (blowup_away_open_immersion I a ''ᵁ ⊤) V hle := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (away_localization_iso_to_section I a).inv ≫ (away_localization_iso_to_section I a).hom ≫
            h₂.appLE (blowup_away_open_immersion I a ''ᵁ ⊤) V hle₂ := by rw [centralizer_adjoin_approx]
      _ = h₂.appLE (blowup_away_open_immersion I a ''ᵁ ⊤) V hle₂ := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have E₁ := IsAffineOpen.SpecMap_appLE_fromSpec h₁ h_affine_open_2 h_affine_open_4 hle
  have E₂ := IsAffineOpen.SpecMap_appLE_fromSpec h₂ h_affine_open_2 h_affine_open_4 hle₂
  rw [← E₁, ← E₂, happ]

theorem scheme_morphism_unique_by_underlying_map {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ proj_scheme_of_ideal I)
    (he : h₁ ≫ blowup_to_spec_2.blowup_to_spec I = h₂ ≫ blowup_to_spec_2.blowup_to_spec I)
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (h₁ ≫ blowup_to_spec_2.blowup_to_spec I))) :
    h₁ = h₂ := by
  classical
  choose twisted_section span_of_evaluation_family hmem hle hnzd using exists_affine_open_with_nonzero_divisor I h₁ h_locally_principal_4
  refine (open_cover_from_pointwise_affine_opens (fun w => (span_of_evaluation_family w : W.Opens)) (fun w => (span_of_evaluation_family w).2) hmem).hom_ext
    h₁ h₂ fun w => ?_
  exact fromSpec_morphisms_agree h₁ h₂ he h_locally_principal_4 (twisted_section w) ((span_of_evaluation_family w : W.Opens)) (span_of_evaluation_family w).2
    (hle w) (hnzd w)

end ideal_sheaf_smooth_resolution

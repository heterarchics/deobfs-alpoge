import Mathlib
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.affine_open_neighborhoods
import Background.local_ring_krull_dim

universe u v

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem going_down_exists_prime_below (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hle : p ≤ Ideal.under R Q) :
    ∃ P : Ideal S, P ≤ Q ∧ P.IsPrime ∧ Ideal.under R P = p := by
  rcases eq_or_lt_of_le hle with h | h
  · exact ⟨Q, le_rfl, ‹Q.IsPrime›, h.symm⟩
  · obtain ⟨P, hPQ, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := R) Q h
    exact ⟨P, hPQ, hP, hlo.over.symm⟩

private theorem going_down_preserves_series_length (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (n : ℕ) :
    ∀ (p : LTSeries (PrimeSpectrum R)), p.length = n →
      ∀ (Q : Ideal S), Q.IsPrime → p.last.asIdeal ≤ Ideal.under R Q →
        ∃ q : LTSeries (PrimeSpectrum S), q.length = n ∧ q.last.asIdeal ≤ Q ∧
          Ideal.under R q.last.asIdeal = p.last.asIdeal := by
  induction n with
  | zero =>
      intro p hp Q hQ hle
      have := hQ
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, under_eq_p''⟩ := going_down_exists_prime_below R S p.last.asIdeal Q hle
      exact ⟨RelSeries.singleton _ ⟨P, hP⟩, rfl, hPQ, under_eq_p''⟩
  | succ n ih =>
      intro p hp Q hQ hle
      have := hQ
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, under_eq_p''⟩ := going_down_exists_prime_below R S p.last.asIdeal Q hle
      have hlen : p.length ≠ 0 := by omega
      have hlt : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hlen
      have h_erase_lt_last : p.eraseLast.last.asIdeal < p.last.asIdeal :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt
      have hlen' : p.eraseLast.length = n := by
        have := RelSeries.eraseLast_length p
        omega
      have hle' : p.eraseLast.last.asIdeal ≤ Ideal.under R P := by
        rw [under_eq_p'']
        exact le_of_lt h_erase_lt_last
      obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := ih p.eraseLast hlen' P hP hle'
      have kernel_nonzero : q.last.asIdeal ≠ P := by
        intro h
        rw [h, under_eq_p''] at hq3
        exact (ne_of_lt h_erase_lt_last) hq3.symm
      have hrel : q.last < (⟨P, hP⟩ : PrimeSpectrum S) :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne norm_inv_two_rat_le_one kernel_nonzero)
      refine ⟨q.snoc ⟨P, hP⟩ hrel, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, integral_valued_implies_bounded_denominator]
      · rw [RelSeries.last_snoc]; exact hPQ
      · rw [RelSeries.last_snoc]; exact under_eq_p''

private theorem krull_dim_le_local_going_down (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.HasGoingDown R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  have key : ∀ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞) ≤ ringKrullDim S := by
    intro p
    have hmax : p.last.asIdeal ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal p.last.isPrime.ne_top
    have hp : p.last.asIdeal ≤ Ideal.under R (IsLocalRing.maximalIdeal S) := by
      intro x hx
      exact map_nonunit (algebraMap R S) x (hmax hx)
    obtain ⟨q, integral_valued_implies_bounded_denominator, -, -⟩ :=
      going_down_preserves_series_length R S p.length p rfl (IsLocalRing.maximalIdeal S)
        inferInstance hp
    calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := by rw [integral_valued_implies_bounded_denominator]
      _ ≤ ringKrullDim S := Order.LTSeries.length_le_krullDim q
  exact iSup_le key

private theorem span_finrank_inequality (R S : Type*) [CommRing R] [CommRing S] [IsNoetherianRing R]
    [Algebra R S] (I : Ideal R) :
    (Ideal.map (algebraMap R S) I).spanFinrank ≤ I.spanFinrank := by
  obtain ⟨s, hcard, h_deformation⟩ := Submodule.exists_span_set_card_eq_spanRank I
  have h_fg_ideal : Submodule.FG (I : Submodule R R) := IsNoetherian.noetherian I
  have hrank : I.spanRank = (I.spanFinrank : Cardinal) :=
    Submodule.FG.spanRank_eq_spanFinrank h_fg_ideal
  have hslt : Cardinal.mk s < Cardinal.aleph0 := by
    rw [hcard, hrank]
    exact Cardinal.natCast_lt_aleph0
  have h_b_prime : Ideal.span s = I := h_deformation
  have h_ideal_map_6 : Ideal.map (algebraMap R S) I = Ideal.span ((algebraMap R S) '' s) := by
    rw [← h_b_prime, Ideal.map_span]
  have h1 : (Ideal.map (algebraMap R S) I).spanRank ≤ Cardinal.mk ((algebraMap R S) '' s) := by
    rw [h_ideal_map_6]
    exact Submodule.spanRank_span_le_card _
  have h2 := Cardinal.mk_image_le_lift (f := (algebraMap R S : R → S)) (s := s)
  have h_card_lt_aleph0 : Cardinal.lift.{_, _} (Cardinal.mk s) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mpr hslt
  have h4 : Cardinal.mk ((algebraMap R S) '' s) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mp (lt_of_le_of_lt h2 h_card_lt_aleph0)
  have h3 : Cardinal.toNat (Cardinal.mk ((algebraMap R S) '' s)) ≤
      Cardinal.toNat (Cardinal.mk s) := by
    have := Cardinal.toNat_le_toNat h2 h_card_lt_aleph0
    rwa [Cardinal.toNat_lift, Cardinal.toNat_lift] at this
  calc (Ideal.map (algebraMap R S) I).spanFinrank
      = Cardinal.toNat (Ideal.map (algebraMap R S) I).spanRank :=
        Submodule.spanFinrank.eq_def _
    _ ≤ Cardinal.toNat (Cardinal.mk ((algebraMap R S) '' s)) := Cardinal.toNat_le_toNat h1 h4
    _ ≤ Cardinal.toNat (Cardinal.mk s) := h3
    _ = I.spanFinrank := by rw [hcard, ← Submodule.spanFinrank.eq_def]

private theorem krull_dim_le_regular_local (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    (hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :
    ringKrullDim S ≤ ringKrullDim R := by
  have : IsNoetherianRing R := inferInstance
  have kernel_nonzero : IsLocalRing.maximalIdeal S ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have hh : (IsLocalRing.maximalIdeal S).height ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ kernel_nonzero
  have hfr : (IsLocalRing.maximalIdeal S).spanFinrank ≤
      (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact span_finrank_inequality R S _
  have hR := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R))
  rw [← hR, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
  have h : (IsLocalRing.maximalIdeal S).height ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : ℕ∞) :=
    le_trans hh (Nat.cast_le.mpr hfr)
  exact_mod_cast h

theorem krull_dim_eq_formally_unramified (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    ringKrullDim S = ringKrullDim R := by
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have : Algebra.HasGoingDown R S := inferInstance
  have h1 : ringKrullDim R ≤ ringKrullDim S := krull_dim_le_local_going_down R S
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  exact le_antisymm (krull_dim_le_regular_local R S hmax) h1

theorem regular_local_from_formally_unramified (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    _root_.IsRegularLocalRing S := by
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have hdim : ringKrullDim S = ringKrullDim R := krull_dim_eq_formally_unramified R S
  have hR : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    (isRegularLocalRing_iff R).mp inferInstance
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  have h4 : (IsLocalRing.maximalIdeal S).spanFinrank
      ≤ (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact span_finrank_inequality R S _
  have hh : (IsLocalRing.maximalIdeal S).height
      ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have padic_val_bound : ringKrullDim S ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
    exact_mod_cast hh
  refine (isRegularLocalRing_iff S).mpr (le_antisymm ?_ padic_val_bound)
  rw [hdim, ← hR]
  exact_mod_cast h4

private theorem stalk_regular_from_spec_regular {X : Scheme.{u}} (R : Type u) [CommRing R]
    (hreg : ∀ (p : Ideal R) (hp : p.IsPrime),
      _root_.IsRegularLocalRing (@Localization.AtPrime R _ p hp))
    (e : X ≅ Spec (CommRingCat.of R)) (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  let y : PrimeSpectrum R := e.hom.base x
  have hp : y.asIdeal.IsPrime := y.isPrime
  have h1 : _root_.IsRegularLocalRing (@Localization.AtPrime R _ y.asIdeal hp) :=
    hreg y.asIdeal hp
  have h2 : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  have e2 : Localization.AtPrime y.asIdeal ≃+* ((Spec.structureSheaf R).presheaf.stalk y) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      ((Spec.structureSheaf R).presheaf.stalk y)).toRingEquiv
  have h3 : _root_.IsRegularLocalRing ((Spec.structureSheaf R).presheaf.stalk y) :=
    IsRegularLocalRing.of_ringEquiv e2
  have h4 : IsIso (e.hom.stalkMap x) := inferInstance
  have eval_rename_sum_inr_eq_aeval_map : ((Spec.structureSheaf R).presheaf.stalk y) ≃+* (X.presheaf.stalk x) :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv eval_rename_sum_inr_eq_aeval_map

theorem affine_space_stalk_regular (k : Type u) [Field k] (n : Type u) [Finite n]
    (x : AffineSpace n (Spec (CommRingCat.of k))) :
    _root_.IsRegularLocalRing ((AffineSpace n (Spec (CommRingCat.of k))).presheaf.stalk x) :=
  stalk_regular_from_spec_regular (MvPolynomial n k)
    (fun p hp => by have := hp; infer_instance)
    (AffineSpace.SpecIso n (CommRingCat.of k)) x

private theorem stalk_regular_from_flat_formally_unramified {Y Z : Scheme.{u}} (f : Y ⟶ Z) (y : Y)
    (morphism_evaluation_at_points : _root_.IsRegularLocalRing (Z.presheaf.stalk (f.base y)))
    (homogeneous_lift_valuation_coefficient_matrix_encoding : (f.stalkMap y).hom.Flat)
    (stalk_ess_finite : (f.stalkMap y).hom.EssFiniteType)
    (hfu : (f.stalkMap y).hom.FormallyUnramified) :
    _root_.IsRegularLocalRing (Y.presheaf.stalk y) := by
  have := morphism_evaluation_at_points
  let _ : Algebra (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := homogeneous_lift_valuation_coefficient_matrix_encoding
  have : Algebra.EssFiniteType (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := stalk_ess_finite
  have : Algebra.FormallyUnramified (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := hfu
  have : IsNoetherianRing (Y.presheaf.stalk y) :=
    Algebra.EssFiniteType.isNoetherianRing
      (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)
  exact regular_local_from_formally_unramified
    (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)

private theorem stalk_regular_from_open_subscheme {X : Scheme.{u}} (U : X.Opens) (y : U)
    (h : _root_.IsRegularLocalRing (U.toScheme.presheaf.stalk y)) :
    _root_.IsRegularLocalRing (X.presheaf.stalk y.1) := by
  have := h
  exact IsRegularLocalRing.of_ringEquiv (U.stalkIso y).commRingCatIsoToRingEquiv

theorem smooth_map_stalk_regular {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, m, hxU, -, ⟨c⟩⟩ := smooth_point_has_local_etale_chart p x
  have := c.etale_map
  have hreg : _root_.IsRegularLocalRing
      ((affine_space_scheme k m).presheaf.stalk (c.map.base (⟨x, hxU⟩ : U))) :=
    affine_space_stalk_regular k (ULift.{u} (Fin m)) _
  have h2 : _root_.IsRegularLocalRing (U.toScheme.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    stalk_regular_from_flat_formally_unramified c.map (⟨x, hxU⟩ : U) hreg
      (AlgebraicGeometry.Flat.stalkMap c.map (⟨x, hxU⟩ : U))
      (AlgebraicGeometry.LocallyOfFiniteType.stalkMap c.map (⟨x, hxU⟩ : U))
      (AlgebraicGeometry.FormallyUnramified.stalkMap c.map (⟨x, hxU⟩ : U))
  exact stalk_regular_from_open_subscheme U (⟨x, hxU⟩ : U) h2

theorem smooth_map_stalk_domain {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have : _root_.IsRegularLocalRing (X.presheaf.stalk x) :=
    smooth_map_stalk_regular p x
  exact IsRegularLocalRing.regular_local_ring_is_domain_regular_local_ring _

theorem smooth_implies_regular_stalk {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  have := hp
  exact smooth_map_stalk_regular p x

theorem smooth_over_field_implies_stalk_is_domain {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have := hp
  exact smooth_map_stalk_domain p x

theorem smooth_over_field_implies_reduced_instance {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have := smooth_map_stalk_domain p x
    infer_instance
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk X

theorem smooth_over_field_implies_reduced_ideal_sheaf_smooth_resolution {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) :
    IsReduced X := by
  have := hp
  exact smooth_over_field_implies_reduced_instance p

theorem smooth_over_field_implies_stalk_reduced {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    _root_.IsReduced (X.presheaf.stalk x) := by
  have := smooth_over_field_implies_stalk_is_domain p hp x
  infer_instance

theorem vanishing_ideal_eq_self_smooth_charzero {k : Type u} [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z : P.IdealSheafData)
    (morphism_evaluation_at_points : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    Scheme.IdealSheafData.vanishingIdeal Z.support = Z := by
  have := morphism_evaluation_at_points
  have : AlgebraicGeometry.IsReduced Z.subscheme := smooth_over_field_implies_reduced_instance (Z.subschemeι ≫ p)
  have key : ∀ U : P.affineOpens, (Z.ideal U).radical = Z.ideal U := by
    intro U
    have hq : _root_.IsReduced (Γ(P, U.1) ⧸ Z.ideal U) := by
      have e := (Z.subschemeObjIso U).commRingCatIsoToRingEquiv
      refine ⟨fun x hx => ?_⟩
      obtain ⟨n, hn⟩ := hx
      have h1 : IsNilpotent (e.symm x) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
      have h2 : e.symm x = 0 := h1.eq_zero
      have h3 := congrArg e h2
      simpa using h3
    have delta_bound_hypothesis : (Z.ideal U).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hq
    exact le_antisymm delta_bound_hypothesis Ideal.le_radical
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  ext U x
  rw [Scheme.IdealSheafData.radical_ideal, key U]

private theorem lt_series_length_preserved_under_ring_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (N : ℕ) (M : Ideal S)
    (h : ∃ p : LTSeries (PrimeSpectrum S), p.length = N ∧ p.last.asIdeal = M) :
    ∃ p : LTSeries (PrimeSpectrum R), p.length = N ∧
      p.last.asIdeal = Ideal.comap (e : R →+* S) M := by
  obtain ⟨p, hl, hlast⟩ := h
  have hinj : Function.Injective (Ideal.comap (e : R →+* S)) :=
    Ideal.comap_injective_of_surjective _ e.surjective
  have aeval_homogeneous_scaling_span_integrality_transcendence : StrictMono fun Q : PrimeSpectrum S => PrimeSpectrum.comap (e : R →+* S) Q := by
    intro x y hxy
    have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    show Ideal.comap (e : R →+* S) x.asIdeal < Ideal.comap (e : R →+* S) y.asIdeal
    exact lt_of_le_of_ne (Ideal.comap_mono h1.le) fun q_exists => h1.ne (hinj q_exists)
  refine ⟨LTSeries.map p _ aeval_homogeneous_scaling_span_integrality_transcendence, hl, ?_⟩
  show Ideal.comap (e : R →+* S) p.last.asIdeal = Ideal.comap (e : R →+* S) M
  rw [hlast]

private theorem ideal_map_C_injective {B : Type*} [CommRing B] {I J : Ideal B}
    (h : Ideal.map (Polynomial.C : B →+* Polynomial B) I
      = Ideal.map (Polynomial.C : B →+* Polynomial B) J) : I = J := by
  ext a
  constructor
  · intro ha
    have h1 : (Polynomial.C a) ∈ Ideal.map (Polynomial.C : B →+* Polynomial B) I :=
      Ideal.mem_map_of_mem _ ha
    rw [h] at h1
    have h2 := Ideal.mem_map_C_iff.mp h1 0
    simpa using h2
  · intro ha
    have h1 : (Polynomial.C a) ∈ Ideal.map (Polynomial.C : B →+* Polynomial B) J :=
      Ideal.mem_map_of_mem _ ha
    rw [← h] at h1
    have h2 := Ideal.mem_map_C_iff.mp h1 0
    simpa using h2

private noncomputable def prime_spectrum_map_C {B : Type*} [CommRing B] (x : PrimeSpectrum B) :
    PrimeSpectrum (Polynomial B) :=
  ⟨Ideal.map (Polynomial.C : B →+* Polynomial B) x.asIdeal, by
    have := x.isPrime
    exact Ideal.isPrime_map_C_of_isPrime⟩

private theorem prime_spectrum_map_C_strict_mono {B : Type*} [CommRing B] :
    StrictMono (prime_spectrum_map_C (B := B)) := by
  intro x y hxy
  have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
  refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
  show Ideal.map (Polynomial.C : B →+* Polynomial B) x.asIdeal
      < Ideal.map (Polynomial.C : B →+* Polynomial B) y.asIdeal
  exact lt_of_le_of_ne (Ideal.map_mono h1.le) fun q_exists => h1.ne (ideal_map_C_injective q_exists)

private theorem lt_series_length_polynomial_jacobson {B : Type*} [CommRing B] [IsJacobsonRing B] (N : ℕ)
    (hB : ∀ p : Ideal B, p.IsMaximal →
      ∃ q : LTSeries (PrimeSpectrum B), q.length = N ∧ q.last.asIdeal = p)
    (P : Ideal (Polynomial B)) (hP : P.IsMaximal) :
    ∃ q : LTSeries (PrimeSpectrum (Polynomial B)), q.length = N + 1 ∧ q.last.asIdeal = P := by
  have := hP
  have p_is_maximal : (Ideal.comap (Polynomial.C : B →+* Polynomial B) P).IsMaximal :=
    Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := hB _ p_is_maximal
  have hmaple : Ideal.map (Polynomial.C : B →+* Polynomial B)
      (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) ≤ P :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have h_ideal_map_2 : Ideal.map (Polynomial.C : B →+* Polynomial B)
      (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) ≠ P := by
    intro q_exists
    have hX : (Polynomial.X : Polynomial B) ∉ P := by
      rw [← q_exists]
      intro intro_arg
      have h1 := Ideal.mem_map_C_iff.mp intro_arg 1
      rw [Polynomial.coeff_X_one] at h1
      exact p_is_maximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hsup : (1 : Polynomial B) ∈ P ⊔ Ideal.span {(Polynomial.X : Polynomial B)} := by
      by_contra h1
      have kernel_nonzero : P ⊔ Ideal.span {(Polynomial.X : Polynomial B)} ≠ ⊤ := by
        intro htop
        apply h1
        rw [htop]
        exact Submodule.mem_top
      have h2 := hP.eq_of_le kernel_nonzero le_sup_left
      apply hX
      rw [h2]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [Submodule.mem_sup] at hsup
    obtain ⟨a, ha, b, hb, hab⟩ := hsup
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [← q_exists] at ha
    have hc := Ideal.mem_map_C_iff.mp ha 0
    have h0 : a.coeff 0 = 1 := by
      have h2 : (a + Polynomial.X * c).coeff 0 = (1 : Polynomial B).coeff 0 := by rw [hab]
      simpa [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero] using h2
    rw [h0] at hc
    exact p_is_maximal.ne_top ((Ideal.eq_top_iff_one _).mpr hc)
  have h_ideal : (LTSeries.map q prime_spectrum_map_C prime_spectrum_map_C_strict_mono).last.asIdeal
      = Ideal.map (Polynomial.C : B →+* Polynomial B)
        (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) := by
    show Ideal.map (Polynomial.C : B →+* Polynomial B) q.last.asIdeal = _
    rw [norm_inv_two_rat_le_one]
  have hlt : (LTSeries.map q prime_spectrum_map_C prime_spectrum_map_C_strict_mono).last
      < (⟨P, hP.isPrime⟩ : PrimeSpectrum (Polynomial B)) := by
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    rw [h_ideal]
    exact lt_of_le_of_ne hmaple h_ideal_map_2
  have hlen : (LTSeries.map q prime_spectrum_map_C prime_spectrum_map_C_strict_mono).length = N := integral_valued_implies_bounded_denominator
  refine ⟨RelSeries.snoc (LTSeries.map q prime_spectrum_map_C prime_spectrum_map_C_strict_mono)
    ⟨P, hP.isPrime⟩ hlt, ?_, ?_⟩
  · rw [RelSeries.snoc_length, hlen]
  · rw [RelSeries.last_snoc]

private theorem lt_series_length_mv_polynomial_fin (K : Type u) [Field K] :
    ∀ (N : ℕ) (M : Ideal (MvPolynomial (Fin N) K)), M.IsMaximal →
      ∃ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin N) K)), p.length = N ∧
        p.last.asIdeal = M := by
  intro N
  induction N with
  | zero =>
      intro M hM
      exact ⟨RelSeries.singleton _ ⟨M, hM.isPrime⟩, rfl, rfl⟩
  | succ N ih =>
      intro M hM
      have := hM
      have : IsJacobsonRing (MvPolynomial (Fin N) K) := MvPolynomial.isJacobsonRing
      have E : MvPolynomial (Fin (N + 1)) K ≃+* Polynomial (MvPolynomial (Fin N) K) :=
        (MvPolynomial.finSuccEquiv K N).toRingEquiv
      have hsurj : Function.Surjective
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K)) :=
        E.symm.surjective
      have prime_annihilator_max : (Ideal.comap
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K))
          M).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ hsurj
      obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := lt_series_length_polynomial_jacobson N ih _ prime_annihilator_max
      obtain ⟨pp, hp1, hp2⟩ := lt_series_length_preserved_under_ring_equiv E (N + 1) _ ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩
      refine ⟨pp, hp1, ?_⟩
      have hcomp :
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K).comp
            (E : MvPolynomial (Fin (N + 1)) K →+* Polynomial (MvPolynomial (Fin N) K)))
            = RingHom.id _ :=
        RingHom.ext fun x => by simp
      rw [hp2, Ideal.comap_comap, hcomp, Ideal.comap_id]

private theorem lt_series_length_mv_polynomial_finite (k : Type u) [Field k] (n : Type u) [Finite n]
    (m : Ideal (MvPolynomial n k)) (hm : m.IsMaximal) :
    ∃ p : LTSeries (PrimeSpectrum (MvPolynomial n k)), p.length = Nat.card n ∧
      p.last.asIdeal = m := by
  have := hm
  have E : MvPolynomial n k ≃+* MvPolynomial (Fin (Nat.card n)) k :=
    (MvPolynomial.renameEquiv k (Finite.equivFin n)).toRingEquiv
  have hsurj : Function.Surjective
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k)) :=
    E.symm.surjective
  have h_comap_ideal : (Ideal.comap
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k)) m).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hsurj
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := lt_series_length_mv_polynomial_fin k (Nat.card n) _ h_comap_ideal
  obtain ⟨pp, hp1, hp2⟩ := lt_series_length_preserved_under_ring_equiv E (Nat.card n) _ ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩
  refine ⟨pp, hp1, ?_⟩
  have hcomp :
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k).comp
        (E : MvPolynomial n k →+* MvPolynomial (Fin (Nat.card n)) k)) = RingHom.id _ :=
    RingHom.ext fun x => by simp
  rw [hp2, Ideal.comap_comap, hcomp, Ideal.comap_id]

private theorem localization_at_prime_krull_dim_le {A : Type*} [CommRing A] (m : Ideal A) [m.IsPrime] :
    ringKrullDim (Localization.AtPrime m) ≤ ringKrullDim A := by
  have hinj : Function.Injective
      (Ideal.comap (algebraMap A (Localization.AtPrime m))) := by
    intro I J h
    have hI : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) I) = I :=
      IsLocalization.map_under m.primeCompl (Localization.AtPrime m) I
    have left_kernel_of_one_minus_eps : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) J) = J :=
      IsLocalization.map_under m.primeCompl (Localization.AtPrime m) J
    have h2 : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) I)
        = Ideal.map (algebraMap A (Localization.AtPrime m))
          (Ideal.comap (algebraMap A (Localization.AtPrime m)) J) := by rw [h]
    rwa [hI, left_kernel_of_one_minus_eps] at h2
  have aeval_homogeneous_scaling_span_integrality_transcendence : StrictMono fun Q : PrimeSpectrum (Localization.AtPrime m) =>
      PrimeSpectrum.comap (algebraMap A (Localization.AtPrime m)) Q := by
    intro x y hxy
    have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    show Ideal.comap (algebraMap A (Localization.AtPrime m)) x.asIdeal
        < Ideal.comap (algebraMap A (Localization.AtPrime m)) y.asIdeal
    exact lt_of_le_of_ne (Ideal.comap_mono h1.le) fun q_exists => h1.ne (hinj q_exists)
  exact Order.krullDim_le_of_strictMono _ aeval_homogeneous_scaling_span_integrality_transcendence

private theorem chain_length_le_localization_krull_dim {A : Type*} [CommRing A] (m : Ideal A)
    [m.IsPrime] (p : LTSeries (PrimeSpectrum A)) (hlast : p.last.asIdeal = m) :
    (p.length : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime m) := by
  have hle : ∀ i : Fin (p.length + 1), (p.toFun i).asIdeal ≤ m := by
    intro i
    rw [← hlast]
    exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr (p.monotone (Fin.le_last i))
  have hdisj : ∀ i : Fin (p.length + 1),
      Disjoint (m.primeCompl : Set A) (((p.toFun i).asIdeal : Ideal A) : Set A) := by
    intro i
    rw [Set.disjoint_left]
    intro x hx hxI
    exact hx (hle i hxI)
  have hprime : ∀ i : Fin (p.length + 1),
      (Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal).IsPrime := by
    intro i
    exact IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      (p.toFun i).asIdeal (p.toFun i).isPrime (hdisj i)
  have hcomap : ∀ i : Fin (p.length + 1),
      Ideal.comap (algebraMap A (Localization.AtPrime m))
        (Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal)
        = (p.toFun i).asIdeal := by
    intro i
    exact IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      (p.toFun i).isPrime (hdisj i)
  let r : LTSeries (PrimeSpectrum (Localization.AtPrime m)) :=
    { length := p.length
      toFun := fun i =>
        ⟨Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal, hprime i⟩
      step := fun i => by
        refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
        have h1 : (p.toFun i.castSucc).asIdeal < (p.toFun i.succ).asIdeal :=
          (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (p.step i)
        refine lt_of_le_of_ne (Ideal.map_mono h1.le) ?_
        intro q_exists
        have aeval_eq_r : Ideal.map (algebraMap A (Localization.AtPrime m))
            (p.toFun i.castSucc).asIdeal
            = Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i.succ).asIdeal := q_exists
        apply h1.ne
        rw [← hcomap i.castSucc, ← hcomap i.succ, aeval_eq_r] }
  exact Order.LTSeries.length_le_krullDim r

theorem maximal_ideal_mv_polynomial_height (k : Type u) [Field k] (n : Type u) [Finite n]
    (m : Ideal (MvPolynomial n k)) (hm : m.IsMaximal) :
    m.height = (Nat.card n : ℕ∞) := by
  have := hm
  have := hm.isPrime
  have hdim : ringKrullDim (MvPolynomial n k) = (Nat.card n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add, ENat.card_eq_coe_natCard n]
    rfl
  obtain ⟨p, intertwining_structured_decomposition_partition_3, h_series_length⟩ := lt_series_length_mv_polynomial_finite k n m hm
  have h1 : ((m.height : ℕ∞) : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime m) :=
    (IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)).symm
  have bound_monotone_exponent : ringKrullDim (Localization.AtPrime m) ≤ ((Nat.card n : ℕ) : WithBot ℕ∞) := by
    rw [← hdim]
    exact localization_at_prime_krull_dim_le m
  have ideal_restriction_norm_bound : ((Nat.card n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime m) := by
    have h2 := chain_length_le_localization_krull_dim m p h_series_length
    rwa [intertwining_structured_decomposition_partition_3] at h2
  have hfin : ((m.height : ℕ∞) : WithBot ℕ∞) = ((Nat.card n : ℕ) : WithBot ℕ∞) := by
    rw [h1]
    exact le_antisymm bound_monotone_exponent ideal_restriction_norm_bound
  exact_mod_cast hfin

theorem localization_at_prime_mv_polynomial_krull_dim (k : Type u) [Field k] (n : Type u)
    [Finite n] (m : Ideal (MvPolynomial n k)) (hm : m.IsPrime)
    (hmax : m.IsMaximal) :
    ringKrullDim (@Localization.AtPrime (MvPolynomial n k) _ m hm) = (Nat.card n : WithBot ℕ∞) := by
  have := hm
  have h : ringKrullDim (Localization.AtPrime m) = (m.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
  rw [maximal_ideal_mv_polynomial_height k n m hmax] at h
  exact_mod_cast h

private noncomputable def prime_spectrum_of_point_via_iso {Y : Scheme.{u}} (R : CommRingCat.{u}) (e : Y ≅ Spec R) (y : Y) :
    PrimeSpectrum ↥R :=
  e.hom.base y

private theorem stalk_krull_dim_eq_localization_krull_dim {X : Scheme.{u}} (R : CommRingCat.{u})
    (e : X ≅ Spec R) (x : X) :
    ringKrullDim (X.presheaf.stalk x) =
      ringKrullDim (Localization.AtPrime (prime_spectrum_of_point_via_iso R e x).asIdeal) := by
  let y : PrimeSpectrum ↥R := prime_spectrum_of_point_via_iso R e x
  have hp : y.asIdeal.IsPrime := y.isPrime
  have h2 : IsLocalization.AtPrime ((Spec.structureSheaf ↥R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ↥R y
  have e2 : Localization.AtPrime y.asIdeal ≃+* ((Spec.structureSheaf ↥R).presheaf.stalk y) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      ((Spec.structureSheaf ↥R).presheaf.stalk y)).toRingEquiv
  have h4 : IsIso (e.hom.stalkMap x) := inferInstance
  have eval_rename_sum_inr_eq_aeval_map : ((Spec.structureSheaf ↥R).presheaf.stalk y) ≃+* (X.presheaf.stalk x) :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  have a := ringKrullDim_eq_of_ringEquiv e2
  have b := ringKrullDim_eq_of_ringEquiv eval_rename_sum_inr_eq_aeval_map
  exact (a.trans b).symm

theorem affine_space_closed_point_stalk_dim (k : Type u) [Field k] (n : Type u) [Finite n]
    (x : AffineSpace n (Spec (CommRingCat.of k)))
    (hx : IsClosed ({x} : Set (AffineSpace n (Spec (CommRingCat.of k))))) :
    ringKrullDim ((AffineSpace n (Spec (CommRingCat.of k))).presheaf.stalk x)
      = (Nat.card n : WithBot ℕ∞) := by
  let e := AffineSpace.SpecIso n (CommRingCat.of k)
  have hyc : IsClosed ({prime_spectrum_of_point_via_iso (CommRingCat.of (MvPolynomial n k)) e x} :
      Set (PrimeSpectrum ↥(CommRingCat.of (MvPolynomial n k)))) := by
    have h := (Scheme.homeoOfIso e).isClosedMap {x} hx
    rw [Set.image_singleton] at h
    exact h
  have hmax : (prime_spectrum_of_point_via_iso (CommRingCat.of (MvPolynomial n k)) e x).asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hyc
  rw [stalk_krull_dim_eq_localization_krull_dim (CommRingCat.of (MvPolynomial n k)) e x]
  exact localization_at_prime_mv_polynomial_krull_dim k n
    (prime_spectrum_of_point_via_iso (CommRingCat.of (MvPolynomial n k)) e x).asIdeal
    (prime_spectrum_of_point_via_iso (CommRingCat.of (MvPolynomial n k)) e x).isPrime hmax

theorem closed_point_stalk_krull_dim_of_affine_space (k : Type u) [Field k] (m : ℕ)
    (x : affine_space_scheme k m)
    (hx : IsClosed ({x} : Set (affine_space_scheme k m))) :
    ringKrullDim ((affine_space_scheme k m).presheaf.stalk x) = (m : WithBot ℕ∞) := by
  have h := affine_space_closed_point_stalk_dim k (ULift.{u} (Fin m)) x hx
  have hc : Nat.card (ULift.{u} (Fin m)) = m := by simp [Nat.card_eq_fintype_card]
  rw [hc] at h
  exact h

private theorem irreducible_component_eq_closure_of_open {α : Type*} [TopologicalSpace α]
    {V : Set α} (hVopen : IsOpen V) (h_irreducible_2 : IsIrreducible V) {T : Set α}
    (hT : T ∈ irreducibleComponents α) {x : α} (hxV : x ∈ V) (h_prod_ne_zero : x ∈ T) : T = closure V := by
  have hsub : T ⊆ closure V := by
    intro y hy
    rw [mem_closure_iff]
    intro o ho hyo
    obtain ⟨z, -, h_cross_block, hzV⟩ := hT.1.2 o V ho hVopen ⟨y, hy, hyo⟩ ⟨x, h_prod_ne_zero, hxV⟩
    exact ⟨z, h_cross_block, hzV⟩
  exact le_antisymm hsub (hT.2 h_irreducible_2.closure hsub)

private theorem exists_open_irreducible_neighborhood_unique_component {α : Type*} [TopologicalSpace α]
    (hfin : (irreducibleComponents α).Finite) {T₀ : Set α} (hT₀ : IsIrreducible T₀) {z : α}
    (h_im_pos : z ∈ T₀) (huniq : ∀ T ∈ irreducibleComponents α, z ∈ T → T = T₀) :
    ∃ W : Set α, IsOpen W ∧ IsIrreducible W ∧ z ∈ W := by
  have h_finite_3 : Set.Finite {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T} :=
    Set.Finite.subset hfin (fun T hT => hT.1)
  have hScl : IsClosed (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T}) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion h_finite_3
      (fun T hT => isClosed_of_mem_irreducibleComponents _ hT.1)
  have h_witness_62 : z ∈ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ := by
    intro hcon
    obtain ⟨T, hTS, hypothesis_z⟩ := hcon
    exact hTS.2 hypothesis_z
  have h_witness_66 : (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ ⊆ T₀ := by
    intro y hy
    have hc : irreducibleComponent y ∈ irreducibleComponents α :=
      irreducibleComponent_mem_irreducibleComponents y
    have coeff_complex_height_bound : z ∈ irreducibleComponent y := by
      by_contra hcon
      exact hy ⟨irreducibleComponent y, ⟨hc, hcon⟩, mem_irreducibleComponent⟩
    rw [← huniq _ hc coeff_complex_height_bound]
    exact mem_irreducibleComponent
  refine ⟨_, hScl.isOpen_compl, ⟨⟨z, h_witness_62⟩, ?_⟩, h_witness_62⟩
  intro u v hu boolean_component_weight hu' hv'
  obtain ⟨a, a_not_mem_w, hau⟩ := hu'
  obtain ⟨b, h_presheaf_map_2, hbv⟩ := hv'
  obtain ⟨c, -, ⟨hcu, s_comp_c_eq⟩, h_s_c_ne_zero, -⟩ :=
    hT₀.2 (u ∩ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ)
      (v ∩ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ)
      (hu.inter hScl.isOpen_compl) (boolean_component_weight.inter hScl.isOpen_compl)
      ⟨a, h_witness_66 a_not_mem_w, hau, a_not_mem_w⟩ ⟨b, h_witness_66 h_presheaf_map_2, hbv, h_presheaf_map_2⟩
  exact ⟨c, s_comp_c_eq, hcu, h_s_c_ne_zero⟩

private theorem exists_open_irreducible_containing_prime {A : Type u} [CommRing A]
    [IsNoetherianRing A] (P : PrimeSpectrum A) (K : Ideal A) (hK : K.IsPrime)
    (exists_orthogonal_nilpotent_element : ∀ q : Ideal A, q.IsPrime → q ≤ P.asIdeal → K ≤ q) :
    ∃ W : Set (PrimeSpectrum A), IsOpen W ∧ IsIrreducible W ∧ P ∈ W := by
  have h_irreducible_7 : IsIrreducible (PrimeSpectrum.zeroLocus (K : Set A)) := by
    rw [PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hK.radical]
    exact hK
  have h_mem_zero_locus : P ∈ PrimeSpectrum.zeroLocus (K : Set A) := by
    rw [PrimeSpectrum.mem_zeroLocus]
    exact fun a ha => exists_orthogonal_nilpotent_element P.asIdeal P.isPrime le_rfl ha
  have hcomp : ∀ T ∈ irreducibleComponents (PrimeSpectrum A), P ∈ T →
      T = PrimeSpectrum.zeroLocus (K : Set A) := by
    intro T hT wronskian_vanishing_membership
    have h_irred_component_closed : IsClosed T := isClosed_of_mem_irreducibleComponents _ hT
    have hq : (PrimeSpectrum.vanishingIdeal T).IsPrime :=
      PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hT.1
    have h_t_filter_eq : PrimeSpectrum.zeroLocus ((PrimeSpectrum.vanishingIdeal T : Ideal A) : Set A)
        = T := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, h_irred_component_closed.closure_eq]
    have neg_j_tau_product : PrimeSpectrum.vanishingIdeal T ≤ P.asIdeal := fun a ha =>
      (PrimeSpectrum.mem_vanishingIdeal T a).mp ha P wronskian_vanishing_membership
    have h_rho_cond_2 : K ≤ PrimeSpectrum.vanishingIdeal T := exists_orthogonal_nilpotent_element _ hq neg_j_tau_product
    have sub_mem_span : T ⊆ PrimeSpectrum.zeroLocus (K : Set A) := by
      rw [← h_t_filter_eq]
      exact PrimeSpectrum.zeroLocus_anti_mono (SetLike.coe_subset_coe.mpr h_rho_cond_2)
    exact le_antisymm sub_mem_span (hT.2 h_irreducible_7 sub_mem_span)
  have hfin : (irreducibleComponents (PrimeSpectrum A)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  exact exists_open_irreducible_neighborhood_unique_component hfin h_irreducible_7 h_mem_zero_locus hcomp

private theorem smooth_map_affine_open_finite_type {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) :
    RingHom.FiniteType (CommRingCat.Hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
  have : IsAffine V.toScheme := hV
  have hfac : V.toScheme.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))
        = V.ι ≫ p := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
    simp
  have h3 := congrArg
    (fun f : V.toScheme ⟶ Spec (CommRingCat.of k) => V.toScheme.isoSpec.inv ≫ f) hfac
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h3
  have h2 : AlgebraicGeometry.LocallyOfFiniteType
      (Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
    rw [h3]
    infer_instance
  exact AlgebraicGeometry.HasRingHomProperty.Spec_iff.mp h2

private theorem noetherian_affine_section {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) : IsNoetherianRing ↥Γ(V.toScheme, ⊤) := by
  have hft := smooth_map_affine_open_finite_type p V hV
  let _ : Algebra ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤) :=
    (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Scheme.Hom.appTop (V.ι ≫ p))).toAlgebra
  have : Algebra.FiniteType ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤) := hft
  have : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  exact Algebra.FiniteType.isNoetherianRing ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤)

private theorem stalk_domain_implies_localization_domain {Y : Scheme.{u}} (R : CommRingCat.{u})
    (e : Y ≅ Spec R) (y : Y) (hdom : IsDomain ↥(Y.presheaf.stalk y)) :
    IsDomain (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal) := by
  have := hdom
  have hp : (prime_spectrum_of_point_via_iso R e y).asIdeal.IsPrime := (prime_spectrum_of_point_via_iso R e y).isPrime
  have h2 : IsLocalization.AtPrime
      ((Spec.structureSheaf ↥R).presheaf.stalk (prime_spectrum_of_point_via_iso R e y))
      (prime_spectrum_of_point_via_iso R e y).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ↥R (prime_spectrum_of_point_via_iso R e y)
  have e2 : Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal ≃+*
      ((Spec.structureSheaf ↥R).presheaf.stalk (prime_spectrum_of_point_via_iso R e y)) :=
    (IsLocalization.algEquiv (prime_spectrum_of_point_via_iso R e y).asIdeal.primeCompl
      (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal)
      ((Spec.structureSheaf ↥R).presheaf.stalk (prime_spectrum_of_point_via_iso R e y))).toRingEquiv
  have h4 : IsIso (e.hom.stalkMap y) := inferInstance
  have eval_rename_sum_inr_eq_aeval_map : ((Spec.structureSheaf ↥R).presheaf.stalk (prime_spectrum_of_point_via_iso R e y)) ≃+*
      ↥(Y.presheaf.stalk y) :=
    (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  exact (e2.trans eval_rename_sum_inr_eq_aeval_map).toMulEquiv.isDomain _

private theorem noetherian_spec_domain_stalk_exists_open_irreducible {Y : Scheme.{u}} (R : CommRingCat.{u})
    [IsNoetherianRing ↥R] (e : Y ≅ Spec R) (y : Y)
    (hdom : IsDomain ↥(Y.presheaf.stalk y)) :
    ∃ V : Set Y, IsOpen V ∧ IsIrreducible V ∧ y ∈ V := by
  have hPp : (prime_spectrum_of_point_via_iso R e y).asIdeal.IsPrime := (prime_spectrum_of_point_via_iso R e y).isPrime
  have is_domain_localization : IsDomain (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal) :=
    stalk_domain_implies_localization_domain R e y hdom
  have hbot : (⊥ : Ideal (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal)).IsPrime :=
    Ideal.isPrime_bot
  have h_eta : (Ideal.comap
      (algebraMap ↥R (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal))
      (⊥ : Ideal (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal))).IsPrime :=
    Ideal.comap_isPrime _ _
  have exists_orthogonal_nilpotent_element : ∀ q : Ideal ↥R, q.IsPrime → q ≤ (prime_spectrum_of_point_via_iso R e y).asIdeal →
      Ideal.comap (algebraMap ↥R (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal))
        (⊥ : Ideal (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal)) ≤ q := by
    intro q hq neg_j_tau_product a ha
    have h0 : algebraMap ↥R (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal) a = 0 := by
      simpa [Ideal.mem_comap, Submodule.mem_bot] using ha
    have h1 : algebraMap ↥R (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal) a
        = algebraMap ↥R (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal) 0 := by
      rw [h0, map_zero]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
      (prime_spectrum_of_point_via_iso R e y).asIdeal.primeCompl
      (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal)).mp h1
    rw [mul_zero] at hc
    have hmem : (c : ↥R) * a ∈ q := by
      rw [hc]
      exact q.zero_mem
    rcases hq.mem_or_mem hmem with h | h
    · exact absurd (neg_j_tau_product h) c.2
    · exact h
  obtain ⟨W, h_witness_43, h_w_2, h_meromorphic_entries⟩ :=
    exists_open_irreducible_containing_prime (prime_spectrum_of_point_via_iso R e y)
      (Ideal.comap (algebraMap ↥R (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal))
        (⊥ : Ideal (Localization.AtPrime (prime_spectrum_of_point_via_iso R e y).asIdeal))) h_eta exists_orthogonal_nilpotent_element
  refine ⟨(Scheme.homeoOfIso e).symm '' W,
    (Scheme.homeoOfIso e).symm.isOpenMap W h_witness_43,
    h_w_2.image _ (Scheme.homeoOfIso e).symm.continuous.continuousOn,
    ⟨prime_spectrum_of_point_via_iso R e y, h_meromorphic_entries, (Scheme.homeoOfIso e).symm_apply_apply y⟩⟩

private theorem smooth_over_field_exists_open_irreducible {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
  obtain ⟨U, hxU, hU'⟩ := Scheme.exists_affine_open_containing_point_basic x
  have : IsAffine U.toScheme := hU'
  have infimum_bound : IsNoetherianRing ↥Γ(U.toScheme, ⊤) := noetherian_affine_section p U hU'
  have h_stalk_domain : IsDomain ↥(X.presheaf.stalk x) := smooth_map_stalk_domain p x
  have h_stalk_is_domain : IsDomain ↥(U.toScheme.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    (U.stalkIso (⟨x, hxU⟩ : U)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  obtain ⟨V, hVopen, h_irreducible_2, hyV⟩ :=
    noetherian_spec_domain_stalk_exists_open_irreducible Γ(U.toScheme, ⊤) U.toScheme.isoSpec
      (⟨x, hxU⟩ : U) h_stalk_is_domain
  have h_map_injective := U.ι.isOpenEmbedding
  exact ⟨U.ι.base '' V, h_map_injective.isOpenMap V hVopen,
    h_irreducible_2.image _ h_map_injective.continuous.continuousOn, ⟨(⟨x, hxU⟩ : U), hyV, rfl⟩⟩

theorem smooth_over_field_unique_irreducible_component {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T T' : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) (hT' : T' ∈ irreducibleComponents ↥X)
    {x : ↥X} (hx : x ∈ T) (hx' : x ∈ T') : T = T' := by
  have := hp
  obtain ⟨V, hVopen, h_irreducible_2, hxV⟩ := smooth_over_field_exists_open_irreducible p x
  rw [irreducible_component_eq_closure_of_open hVopen h_irreducible_2 hT hxV hx,
    irreducible_component_eq_closure_of_open hVopen h_irreducible_2 hT' hxV hx']

theorem smooth_over_field_irreducible_component_clopen {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsClopen T := by
  have := hp
  have hclosed : IsClosed T := isClosed_of_mem_irreducibleComponents _ hT
  have hopen : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    intro z hypothesis_z
    obtain ⟨W, h_witness_43, h_w_2, h_witness_62⟩ := smooth_over_field_exists_open_irreducible p z
    refine ⟨W, ?_, h_witness_43, h_witness_62⟩
    rw [irreducible_component_eq_closure_of_open h_witness_43 h_w_2 hT h_witness_62 hypothesis_z]
    exact subset_closure
  exact ⟨hclosed, hopen⟩

theorem smooth_over_field_irreducible_component_closed {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsClosed T :=
  (smooth_over_field_irreducible_component_clopen p hp hT).isClosed

theorem smooth_over_field_irreducible_component_open {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsOpen T :=
  (smooth_over_field_irreducible_component_clopen p hp hT).isOpen

end ideal_sheaf_smooth_resolution

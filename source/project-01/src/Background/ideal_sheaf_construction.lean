import Mathlib
import Background.pushforward_ideal_filtration
import Background.constant_rank_morphism
import Background.ideal_sheaf_localization_4
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev smooth_ideal_sheaf_data_family : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData), gen_generic_preservation I →
      ∀ E : List X.IdealSheafData, tale_covering_condition p E → tower_resolution_data p I E

abbrev spec_map_of_field_hom (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom f)

theorem spec_map_of_field_hom_eq (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    spec_map_of_field_hom k K f = Spec.map (CommRingCat.ofHom f) := rfl

instance spec_map_field_hom_surjective (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Surjective (spec_map_of_field_hom k K f) := by
  have hk : Subsingleton (PrimeSpectrum k) := by
    refine ⟨fun x y => ?_⟩
    have hx : x.asIdeal = ⊥ := x.asIdeal.eq_bot_or_top.resolve_right x.isPrime.ne_top
    have hy : y.asIdeal = ⊥ := y.asIdeal.eq_bot_or_top.resolve_right y.isPrime.ne_top
    exact PrimeSpectrum.ext (hx.trans hy.symm)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  refine ⟨fun y => ⟨x, ?_⟩⟩
  exact Subsingleton.elim (α := PrimeSpectrum k) _ _

instance spec_map_field_hom_flat (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Flat (spec_map_of_field_hom k K f) := by
  show Flat (Spec.map (CommRingCat.ofHom f))
  let _inst : Algebra k K := f.toAlgebra
  have homogeneous_lift_valuation_coefficient_matrix_encoding : Module.Flat k K := inferInstance
  have hf : RingHom.Flat (CommRingCat.ofHom f).hom := homogeneous_lift_valuation_coefficient_matrix_encoding
  exact HasRingHomProperty.Spec_iff.mpr hf

structure ideal_sheaf_construction_axioms (A : smooth_ideal_sheaf_data_family.{u}) : Prop where
  pushforward :
    ∀ (k : Type u) [Field k] [CharZero k] (S X : Scheme.{u})
      (pS : S ⟶ Spec (CommRingCat.of k)) (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth pS] [AlgebraicGeometry.LocallyOfFiniteType pS]
      [AlgebraicGeometry.QuasiCompact pS]
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (j : S ⟶ X) [IsClosedImmersion j] (_ : j ≫ p = pS)
      (c : ℕ) (_ : 1 ≤ c) (_ : constant_rank_condition p j c)
      (I : S.IdealSheafData) (hI : gen_generic_preservation I)
      (hIX : gen_generic_preservation (pushforward_ideal j I))
      (h_intro_110 : tale_covering_condition pS ([] : List S.IdealSheafData))
      (h_eval_ne_prob : tale_covering_condition p ([] : List X.IdealSheafData)),
      filtration_descends_along_closed_immersion j (A k S pS I hI [] h_intro_110).toblowup_sequence
        (A k X p (pushforward_ideal j I) hIX [] h_eval_ne_prob).toblowup_sequence
  base_change :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : gen_generic_preservation I)
      (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (spec_map_of_field_hom k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (spec_map_of_field_hom k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (spec_map_of_field_hom k K f))]
      (hI' : gen_generic_preservation (I.comap (pullback.fst p (spec_map_of_field_hom k K f))))
      (h_k_exists_2 : tale_covering_condition (pullback.snd p (spec_map_of_field_hom k K f))
        (E.map fun D => D.comap (pullback.fst p (spec_map_of_field_hom k K f)))),
      stratification_lift (pullback.fst p (spec_map_of_field_hom k K f))
        (A K (pullback p (spec_map_of_field_hom k K f)) (pullback.snd p (spec_map_of_field_hom k K f))
          (I.comap (pullback.fst p (spec_map_of_field_hom k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (spec_map_of_field_hom k K f))) h_k_exists_2).toblowup_sequence
        (A k X p I hI E hE).toblowup_sequence
  inductive_step_5 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : gen_generic_preservation I)
      (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (spec_map_of_field_hom k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (spec_map_of_field_hom k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (spec_map_of_field_hom k K f))]
      (hI' : gen_generic_preservation (I.comap (pullback.fst p (spec_map_of_field_hom k K f))))
      (h_k_exists_2 : tale_covering_condition (pullback.snd p (spec_map_of_field_hom k K f))
        (E.map fun D => D.comap (pullback.fst p (spec_map_of_field_hom k K f)))),
      morphism_respects_complexes (pullback.fst p (spec_map_of_field_hom k K f))
        (A K (pullback p (spec_map_of_field_hom k K f)) (pullback.snd p (spec_map_of_field_hom k K f))
          (I.comap (pullback.fst p (spec_map_of_field_hom k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (spec_map_of_field_hom k K f))) h_k_exists_2).toblowup_sequence
        (A k X p I hI E hE).toblowup_sequence
  ideal_sheaf_axiom :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : gen_generic_preservation I)
      (E : List X.IdealSheafData) (hE : tale_covering_condition p E),
      (A k X p I hI E hE).terminal_ideal = ⊤
  inductive_step_bound :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : gen_generic_preservation I)
      (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (_ : φ ≫ p = p')
      (hI' : gen_generic_preservation (I.comap φ))
      (h_k_exists_2 : tale_covering_condition p' (E.map fun D => D.comap φ)),
      stratification_lift φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_k_exists_2).toblowup_sequence
        (A k X p I hI E hE).toblowup_sequence
  h_inductive_step_4 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : gen_generic_preservation I)
      (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
      (_ : φ ≫ p = p')
      (hI' : gen_generic_preservation (I.comap φ))
      (h_k_exists_2 : tale_covering_condition p' (E.map fun D => D.comap φ)),
      morphism_respects_complexes φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_k_exists_2).toblowup_sequence
        (A k X p I hI E hE).toblowup_sequence

namespace ideal_sheaf_construction_axioms

theorem ideal_sheaf_construction_has_property {A : smooth_ideal_sheaf_data_family.{u}} (h : ideal_sheaf_construction_axioms A)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) :
    (A k X p I hI E hE).terminal_ideal_is_top :=
  (tower_resolution_data.terminal_ideal_is_top_iff _).mpr (h.ideal_sheaf_axiom k X p I hI E hE)

end ideal_sheaf_construction_axioms

end ideal_sheaf_smooth_resolution

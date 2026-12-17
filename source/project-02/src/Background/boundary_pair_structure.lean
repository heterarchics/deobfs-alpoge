import Mathlib
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.scheme_iso_restriction
import Background.comap_subscheme_isomorphism
import Background.ideal_sheaf_decomposition
import Background.pullback_torsion_data
import Background.monomial_ideal_sheaf
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure boundary_pair_structure : Prop where
  inductive_hypothesis_main_statement : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}
  torsion_good_hyp : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
      locally_generated_by_chart T.stratum_inclusion Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → ideal_sheaf_order J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      ideal_sheaf_data_comap π Z ^ c * J' = J.comap π →
    ∀ C' : Set ↥X', is_maximal_irreducible_subset C' (↑(ideal_sheaf_data_comap π Z).support : Set ↥X') →
      ¬ C' ⊆ (↑J'.support : Set ↥X')
  torsion_good_implies : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (I : T.scheme.IdealSheafData) (y : ↥(T.base_change_along_field_ext L f).scheme),
      ideal_sheaf_order (I.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))) y =
        ideal_sheaf_order I ((pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)).base y)
  good_hyp_impl : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
      locally_generated_by_chart T.stratum_inclusion Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → ideal_sheaf_order J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      ideal_sheaf_data_comap π Z ^ c * J' = J.comap π →
    ∀ x' : ↥X', x' ∈ (ideal_sheaf_data_comap π Z).support → ideal_sheaf_order J' x' ≤ (c : ℕ∞)
  torsion_good_hypotheses_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
      (T.base_change_along_field_ext L f).good_hypotheses →
    ∀ M N : T.scheme.IdealSheafData,
      factorization_with_support_condition T.boundary T.ideal M N →
      factorization_with_support_condition (T.base_change_along_field_ext L f).boundary (T.base_change_along_field_ext L f).ideal
        (M.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
        (N.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
  h_torsion_prop : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      (T.pullback_structure Y q h).good_hypotheses →
    ∀ M N : T.scheme.IdealSheafData,
      factorization_with_support_condition T.boundary T.ideal M N →
      factorization_with_support_condition (T.pullback_structure Y q h).boundary (T.pullback_structure Y q h).ideal
        (M.comap h) (N.comap h)
  h_torsion : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∃ M N : T.scheme.IdealSheafData, factorization_with_support_condition T.boundary T.ideal M N
  good_hyp_implication : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ M N M' N' : T.scheme.IdealSheafData,
      factorization_with_support_condition T.boundary T.ideal M N →
      factorization_with_support_condition T.boundary T.ideal M' N' →
      M = M' ∧ N = N'
  torsion_good : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
      locally_generated_by_chart T.stratum_inclusion Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
    ∀ D ∈ T.boundary,
    ∀ C' : Set ↥X', is_maximal_irreducible_subset C' (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') →
      ∃ (η' : ↥X') (C : Set ↥T.scheme),
        C' = closure {η'} ∧
        η' ∉ (ideal_sheaf_data_comap π Z).support ∧
        is_maximal_irreducible_subset C (↑D.support : Set ↥T.scheme) ∧
        ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
        C = closure {π.base η'}
  boundary_theory_cls : boundary_theory_class.{u}

end ideal_sheaf_smooth_resolution

end

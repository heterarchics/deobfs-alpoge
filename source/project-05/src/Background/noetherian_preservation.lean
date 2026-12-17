import Mathlib
import Background.proper_ideal_sheaf_cover
import Background.cosimplicial_transitions
import Background.affine_space_coordinates
import Background.smooth_invariant_properties
import Background.affine_open_neighborhoods
import Background.ideal_sheaf_construction
import Background.affine_embedding_tower
import Background.noetherian_scheme_immersion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace ideal_sheaf_smooth_resolution

theorem noetherian_of_locally_finite_type {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  constructor

theorem noetherian_iso_invariant {X Y : Scheme.{u}} (e : X ≅ Y)
    [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian Y := by
  have : AlgebraicGeometry.LocallyOfFiniteType e.inv := inferInstance
  have : AlgebraicGeometry.QuasiCompact e.inv := inferInstance
  exact noetherian_of_locally_finite_type e.inv

theorem noetherian_of_ideal_condition {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : normalized_blowup π I) :
    AlgebraicGeometry.IsNoetherian X' := by
  have : AlgebraicGeometry.IsProper π := normalized_blowup_is_proper.{u} X X' π I h
  have : AlgebraicGeometry.LocallyOfFiniteType π := inferInstance
  have : AlgebraicGeometry.QuasiCompact π := inferInstance
  exact noetherian_of_locally_finite_type π

theorem normalized_blowup.noetherian_scheme_from_condition {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : normalized_blowup π I) :
    AlgebraicGeometry.IsNoetherian X' :=
  noetherian_of_ideal_condition h

instance affine_space_noetherian (k : Type u) [Field k] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian (affine_space k n) := by
  have : IsNoetherianRing ↑(CommRingCat.of (MvPolynomial n k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial n k))
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MvPolynomial n k))) := inferInstance
  exact noetherian_iso_invariant
    (AlgebraicGeometry.AffineSpace.SpecIso n (CommRingCat.of k)).symm

theorem filtration_term_noetherian {X : Scheme.{u}} (B : blowup_sequence X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ B.length) :
    AlgebraicGeometry.IsNoetherian (B.blowup_sequence_term i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    exact noetherian_iso_invariant B.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    exact @noetherian_of_ideal_condition (B.blowup_sequence_term n) (B.blowup_sequence_term (n + 1)) (ih (le_of_lt hn)) _ _
      (B.cosimplicial_object_succ_center_commutative n hn)

instance blowup_sequence.filtration_top_noetherian {X : Scheme.{u}} (B : blowup_sequence X)
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian B.top :=
  filtration_term_noetherian B B.length le_rfl

theorem stratification_term_noetherian {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (i : ℕ)
    (hi : i ≤ S.edge_length) :
    AlgebraicGeometry.IsNoetherian (S.step_three i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have : AlgebraicGeometry.IsNoetherian S.ambient_affine_space :=
      affine_space_noetherian k (ULift.{u, 0} (Fin S.dim))
    exact noetherian_iso_invariant S.chain_from_embedding.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < S.edge_length := hi
    exact @noetherian_of_ideal_condition (S.step_three n) (S.step_three (n + 1)) (ih (le_of_lt hn)) _ _
      (S.chain_from_embedding.cosimplicial_object_succ_center_commutative n hn)

theorem all_stages_noetherian_from_smooth_data (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    all_stages_noetherian A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _ i hi
  exact stratification_term_noetherian (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) i hi

end ideal_sheaf_smooth_resolution

import Mathlib
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_conditions_2
import Background.ideal_sheaf_cover_invariants
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_list_equivalence

def boundary_condition_ideal_sheaf_list_equivalence {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure valid_triple (T : torsion_data.{u}) : Prop where
  valid : T.good_hypotheses
  boundary_condition_2 : ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, boundary_condition_ideal_sheaf_list_equivalence T.boundary T.ideal x

theorem valid_triple.valid_triple_of_property {T : torsion_data.{u}}
    (h : valid_monomial_triple T) : valid_triple T :=
  ⟨h.valid, fun x _ => h.monomial x⟩

structure tower_data_axioms (P : ℕ → Prop) (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  tower_data :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).blowup_sequence_term i)) ⊆
          tower_with_ideal_data.boundary_support_union (F T) i
  cert :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ i < (F T).length,
        ideal_sheaf_relation ((F T).blowup_sequence_term i) (tower_with_ideal_data.composed_projection (F T) i) ((F T).ideal i) T.mult
          (tower_with_ideal_data.boundary_support_union (F T) i) ((F T).center i)
  base_change :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
        torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
          valid_triple ((T.base_change_along_field_ext L f).set_boundary E') →
            P ((T.base_change_along_field_ext L f).set_boundary E').dim →
              stratification_lift
                (Limits.pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
                (F ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence (F T).toblowup_sequence
  inductive_step_4 :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
        torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
          valid_triple ((T.base_change_along_field_ext L f).set_boundary E') →
            P ((T.base_change_along_field_ext L f).set_boundary E').dim →
              morphism_respects_complexes
                (Limits.pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
                (F ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence (F T).toblowup_sequence
  center_eq :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = refined_ideal_sheaf ((F T).ideal i) T.mult ((F T).boundary i)
  w_tower_axiom :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ i < (F T).length, minimal_cover_size ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  power_bound_by_two_pow_size :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (def_reindex_slice ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (def_reindex_slice ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  tower_data_2 :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ ideal_sheaf_vanishing_set ((F T).ideal i) T.mult,
        boundary_condition_ideal_sheaf_list_equivalence ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).blowup_sequence_term i)).Nonempty
  ideal_sheaf_construction_has_property :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      tower_with_ideal_data.terminal_ideal_is_top (F T)
  inductive_step_bound :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
        ∀ (E' : List Y.IdealSheafData),
          torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
            valid_triple ((T.pullback_structure Y q h).set_boundary E') →
              P ((T.pullback_structure Y q h).set_boundary E').dim →
                stratification_lift h
                  (F ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence (F T).toblowup_sequence
  h_inductive_step_3 :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.stratum_inclusion = q →
        ∀ (E' : List Y.IdealSheafData),
          torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
            valid_triple ((T.pullback_structure Y q h).set_boundary E') →
              P ((T.pullback_structure Y q h).set_boundary E').dim →
                morphism_respects_complexes h
                  (F ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence (F T).toblowup_sequence
  h_valid_tower :
    ∀ (T : torsion_data.{u}), valid_triple T → P T.dim →
      ideal_sheaf_vanishing_set T.ideal T.mult = ∅ → (F T).length = 0

def smooth_pullback_ideal_compatibility : Prop :=
  ∀ (T : torsion_data.{u}), valid_triple T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      valid_triple (T.pullback_structure Y q h) →
      ((minimal_cover_size (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (def_reindex_slice T.ideal T.mult T.boundary).Le
            (def_reindex_slice (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((def_reindex_slice T.ideal T.mult T.boundary).rank =
              (def_reindex_slice (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (def_reindex_slice T.ideal T.mult T.boundary).value =
              (def_reindex_slice (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (def_reindex_slice T.ideal T.mult T.boundary).positions_list =
              (def_reindex_slice (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).positions_list) →
          refined_ideal_sheaf (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (refined_ideal_sheaf T.ideal T.mult T.boundary).comap h) ∧
        ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap h = ⊤ →
          (def_reindex_slice T.ideal T.mult T.boundary).lt_2
              (def_reindex_slice (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minimal_cover_size (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

theorem smooth_implies_tower_existence (H : smooth_pullback_ideal_compatibility.{u}) : monomial_comparison_main.{u} := by
  intro T hT Y q h _ hq hT'
  exact H T (valid_triple.valid_triple_of_property hT) Y q h hq
    (valid_triple.valid_triple_of_property hT')

end ideal_sheaf_list_equivalence

end ideal_sheaf_smooth_resolution

end

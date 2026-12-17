import Mathlib
import Background.ideal_data_subscheme
import Background.comap_ideal_sheaf_lift
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_jacobian_3
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.closed_immersion_pullback
import Background.list_take_sheaf_equiv
import Background.boundary_divisor_smooth
import Background.smooth_pullback_ideal
import Background.diagram_sequence_construction
import Background.krull_dim_subscheme
import Background.boundary_subscheme_smooth
import Background.scheme_morphism_properties
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.smooth_disjoint_components
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem boundary_connected_component_irreducible (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (j : ℕ) (hj : j < T.boundary.length) (z : ↥(T.boundary.get ⟨j, hj⟩).subscheme) :
    IsIrreducible (connectedComponent z) := by
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    boundary_subscheme_noetherian_ideal_sheaf_boundary_tower T hV j hj
  have theorem_aux : ideal_sheaf_smooth_over_field T.stratum_inclusion (T.boundary.get ⟨j, hj⟩) :=
    boundary_satisfies_predicate T hV j hj
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) :=
    ((ideal_sheaf_smooth_over_field_iff T.stratum_inclusion (T.boundary.get ⟨j, hj⟩)).mp theorem_aux).2
  have hsep := smooth_implies_disjoint_components_proof T.base (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) aeval_homogeneous_scaling_span_integrality_transcendence
  have h1 : connectedComponent z ⊆ irreducibleComponent z :=
    connected_component_subset_irreducible_component hsep
      (irreducibleComponent_mem_irreducibleComponents z) mem_irreducibleComponent
  have h2 : irreducibleComponent z ⊆ connectedComponent z :=
    (isIrreducible_irreducibleComponent (x := z)).2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent
  have he : connectedComponent z = irreducibleComponent z := Set.Subset.antisymm h1 h2
  rw [he]
  exact isIrreducible_irreducibleComponent

theorem open_support_compatible_with_flat_pullback {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (D : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (hirr : ∀ w : ↥D.subscheme, IsIrreducible (connectedComponent w))
    (hN : TopologicalSpace.NoetherianSpace ↥D.subscheme)
    (hN' : TopologicalSpace.NoetherianSpace ↥(D.comap g).subscheme)
    (hopen : IsOpen {w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A})
    (h_ball_is_open : IsOpen {w : ↥(D.comap g).subscheme |
      connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}) :
    ideal_data_of_open_subscheme (D.comap g)
        ⟨{w : ↥(D.comap g).subscheme |
            connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}, h_ball_is_open⟩ =
      (ideal_data_of_open_subscheme D
        ⟨{w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A}, hopen⟩).comap g := by
  have := hN
  have := hN'
  exact flat_comap_closed_subscheme_comap g D A hA ⟨_, hopen⟩ ⟨_, h_ball_is_open⟩ rfl rfl
    (TopologicalSpace.NoetherianSpace.set_of_contained_in_closed_is_closed ↥D.subscheme
      (⇑D.subschemeι.base ⁻¹' A))
    (TopologicalSpace.NoetherianSpace.set_of_contained_in_closed_is_closed
      ↥(D.comap g).subscheme
      (⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A))) hirr

private theorem list_map_comap_elementwise {X Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (F : List Y.IdealSheafData) (hF : F = E.map (fun D => D.comap g)) (j : ℕ)
    (hj : j < E.length) (hj' : j < F.length) :
    F.get ⟨j, hj'⟩ = (E.get ⟨j, hj⟩).comap g := by
  subst hF
  simp [List.get_eq_getElem]

private theorem boundary_component_compatible_with_flat_morphism (T T' : torsion_data.{u}) (hV : T.good_hypotheses)
    (hV' : T'.good_hypotheses) (g : T'.scheme ⟶ T.scheme) (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < T'.boundary.length)
    (hD : T'.boundary.get ⟨j, hj'⟩ = (T.boundary.get ⟨j, hj⟩).comap g)
    (hcs : ideal_sheaf_vanishing_set T'.ideal T'.mult = ⇑g.base ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (ideal_sheaf_vanishing_set T.ideal T.mult)) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T' j hj' = (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap g := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  have hopen := boundary_connected_component_open T hV j hj
  have h_ball_is_open := boundary_connected_component_open T' hV' j hj'
  have hirr : ∀ w : ↥(T.boundary.get ⟨j, hj⟩).subscheme, IsIrreducible (connectedComponent w) :=
    fun w => boundary_connected_component_irreducible T hV j hj w
  have hN : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    boundary_subscheme_noetherian_ideal_sheaf_boundary_tower T hV j hj
  have hN' : TopologicalSpace.NoetherianSpace ↥(T'.boundary.get ⟨j, hj'⟩).subscheme :=
    boundary_subscheme_noetherian_ideal_sheaf_boundary_tower T' hV' j hj'
  have key : ∀ (D' : T'.scheme.IdealSheafData), D' = (T.boundary.get ⟨j, hj⟩).comap g →
      ∀ (S' : Set ↥D'.subscheme),
        S' = {w : ↥D'.subscheme | connectedComponent w ⊆
            ⇑D'.subschemeι.base ⁻¹' (⇑g.base ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult)} →
        ∀ (h_is_open_3 : IsOpen S'), TopologicalSpace.NoetherianSpace ↥D'.subscheme →
          ideal_data_of_open_subscheme D' ⟨S', h_is_open_3⟩ =
            (ideal_data_of_open_subscheme (T.boundary.get ⟨j, hj⟩) ⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, hopen⟩).comap g := by
    rintro D' rfl S' rfl h_is_open_3 hNN
    exact open_support_compatible_with_flat_pullback g (T.boundary.get ⟨j, hj⟩)
      (ideal_sheaf_vanishing_set T.ideal T.mult) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hirr hN hNN hopen h_is_open_3
  have h_set_eq_singleton : boundary_support_set_ideal_sheaf_smooth_resolution T' j hj' =
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹'
          (⇑g.base ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult)} :=
    congrArg (fun A : Set ↥T'.scheme =>
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹' A}) hcs
  rw [boundary_component_eq_open_support T j hj hopen, boundary_component_eq_open_support T' j hj' h_ball_is_open]
  exact key _ hD _ h_set_eq_singleton h_ball_is_open hN'

theorem boundary_component_smooth_base_change (T : torsion_data.{u}) (hV : T.good_hypotheses) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.stratum_inclusion = q) (hV' : (T.pullback_structure Y q h).good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.pullback_structure Y q h).boundary.length) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.pullback_structure Y q h) j hj' =
      (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  have hfl : AlgebraicGeometry.Flat h := inferInstance
  have hD : (T.pullback_structure Y q h).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap h :=
    list_map_comap_elementwise h T.boundary (T.pullback_structure Y q h).boundary
      (torsion_data.pullback_boundary T Y q h) j hj hj'
  have hcs : ideal_sheaf_vanishing_set (T.pullback_structure Y q h).ideal (T.pullback_structure Y q h).mult =
      ⇑h.base ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult :=
    ideal_sheaf_boundary_tower.ideal_comap_smooth_commutes T hV Y q h hq T.mult
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (ideal_sheaf_vanishing_set T.ideal T.mult) :=
    order_locus_is_closed T.base T.stratum_inclusion T.ideal T.mult
  exact boundary_component_compatible_with_flat_morphism T (T.pullback_structure Y q h) hV hV' h hfl j hj hj' hD hcs nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

theorem boundary_component_field_extension_base_change (T : torsion_data.{u}) (hV : T.good_hypotheses) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) (hV' : (T.base_change_along_field_ext L f).good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.base_change_along_field_ext L f).boundary.length) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.base_change_along_field_ext L f) j hj' =
      (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  have hfl : AlgebraicGeometry.Flat (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) :=
    fiber_over_field_is_flat T L f
  have hD : (T.base_change_along_field_ext L f).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) :=
    list_map_comap_elementwise (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) T.boundary
      (T.base_change_along_field_ext L f).boundary (torsion_data.base_change_boundary_eq T L f) j hj hj'
  have hcs : ideal_sheaf_vanishing_set (T.base_change_along_field_ext L f).ideal (T.base_change_along_field_ext L f).mult =
      ⇑(pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)).base ⁻¹'
        ideal_sheaf_vanishing_set T.ideal T.mult :=
    support_comap_preimage T.stratum_inclusion (CommRingCat.ofHom f) T.ideal T.mult
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (ideal_sheaf_vanishing_set T.ideal T.mult) :=
    order_locus_is_closed T.base T.stratum_inclusion T.ideal T.mult
  exact boundary_component_compatible_with_flat_morphism T (T.base_change_along_field_ext L f) hV hV'
    (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) hfl j hj hj' hD hcs nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

end ideal_sheaf_smooth_resolution

end

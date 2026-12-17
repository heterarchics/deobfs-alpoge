import Mathlib
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace torsion_data

def pullback_of_structure (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) : torsion_data.{u} where
  base := k'
  instField := inferInstance
  scheme := Y
  stratum_inclusion := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map fun D => D.comap h

theorem pullback_base_field_torsion_data_pullback_tower_2 (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_of_structure Y k' q h).base = k' := rfl

@[simp] theorem pullback_scheme_torsion_data_pullback_tower_2 (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_of_structure Y k' q h).scheme = Y := rfl

theorem pullback_structure_morphism (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_of_structure Y k' q h).stratum_inclusion = q := rfl

@[simp] theorem pullback_ideal_eq_comap_torsion_data_pullback_tower (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_of_structure Y k' q h).ideal = T.ideal.comap h := rfl

@[simp] theorem pullback_multiplicity_preserved (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_of_structure Y k' q h).mult = T.mult := rfl

@[simp] theorem pullback_boundary_eq_map_comap_torsion_data_pullback_tower (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_of_structure Y k' q h).boundary = T.boundary.map fun D => D.comap h := rfl

theorem pullback_with_base_field_eq_specialized (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    T.pullback_of_structure Y T.base q h = T.pullback_structure Y q h :=
  rfl

theorem pullback_boundary_length_preserved (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_of_structure Y k' q h).boundary.length = T.boundary.length :=
  List.length_map _

theorem specialized_pullback_boundary_length_preserved (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_structure Y q h).boundary.length = T.boundary.length :=
  (congrArg List.length (torsion_data.pullback_boundary T Y q h)).trans (List.length_map _)

end torsion_data

def pullback_boundary_index_cast (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullback_of_structure Y k' q h).boundary.length :=
  Fin.cast (torsion_data.pullback_boundary_length_preserved T Y k' q h).symm

theorem pullback_boundary_index_cast_val (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((pullback_boundary_index_cast T Y k' q h j : Fin (T.pullback_of_structure Y k' q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def specialized_pullback_boundary_index_cast (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullback_structure Y q h).boundary.length :=
  Fin.cast (torsion_data.specialized_pullback_boundary_length_preserved T Y q h).symm

theorem specialized_pullback_boundary_index_cast_val (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((specialized_pullback_boundary_index_cast T Y q h j : Fin (T.pullback_structure Y q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def is_maximal_irreducible_subset {Y : Scheme.{u}} (C S : Set ↥Y) : Prop :=
  IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C

theorem ideal_sheaf_data_membership_iff_maximal_irreducible {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ maximal_irreducible_components L J ↔ is_maximal_irreducible_subset C ↑(sup_ideal_from_list L J).support :=
  Iff.rfl

abbrev extend_ideal_sheaf_list {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : List X'.IdealSheafData :=
  L.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]

theorem extend_ideal_sheaf_list_length {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    (extend_ideal_sheaf_list π Z L).length = L.length + 1 := by
  simp [extend_ideal_sheaf_list]

def extend_ideal_sheaf_list_index_cast {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    Fin (extend_ideal_sheaf_list π Z L).length :=
  Fin.cast (extend_ideal_sheaf_list_length π Z L).symm j.castSucc

theorem extend_ideal_sheaf_list_index_cast_val {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    ((extend_ideal_sheaf_list_index_cast π Z L j : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ) = (j : ℕ) := rfl

def last_index_in_extended_list {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Fin (extend_ideal_sheaf_list π Z L).length :=
  Fin.cast (extend_ideal_sheaf_list_length π Z L).symm (Fin.last L.length)

theorem last_index_nat_eq_length {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    ((last_index_in_extended_list π Z L : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ) = L.length := rfl

def filter_indices_via_embedding {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (extend_ideal_sheaf_list π Z L).length)) : Finset (Fin L.length) :=
  Finset.univ.filter fun j => extend_ideal_sheaf_list_index_cast π Z L j ∈ J'

theorem mem_filter_indices_iff_ideal_sheaf_smooth_resolution_2 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (extend_ideal_sheaf_list π Z L).length)) (j : Fin L.length) :
    j ∈ filter_indices_via_embedding π Z L J' ↔ extend_ideal_sheaf_list_index_cast π Z L j ∈ J' := by
  simp [filter_indices_via_embedding]

def subscheme_open_from_cover {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (sup_ideal_from_list L J).subscheme.Opens :=
  ⟨⇑(sup_ideal_from_list L J).subschemeι ⁻¹' ⋃₀ 𝒞, base_result_concludes_main_package⟩

def ideal_sheaf_data_from_cover {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    Y.IdealSheafData :=
  Scheme.Hom.ker ((subscheme_open_from_cover L J 𝒞 base_result_concludes_main_package).ι ≫ (sup_ideal_from_list L J).subschemeι)

theorem ideal_sheaf_data_from_cover_unfold {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ideal_sheaf_data_from_cover L J 𝒞 base_result_concludes_main_package =
      Scheme.Hom.ker ((subscheme_open_from_cover L J 𝒞 base_result_concludes_main_package).ι ≫ (sup_ideal_from_list L J).subschemeι) := rfl

structure boundary_theory_class : Prop where
  h_boundary : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ J : Finset (Fin T.boundary.length),
      (maximal_irreducible_components T.boundary J).Nonempty → J.card < scheme_dim T.scheme
  flat_boundary_ideal_pullback : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullback_of_structure Y k' q g).good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
        𝒞 ⊆ maximal_irreducible_components T.boundary J →
        ∀ base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
          ∃ h_is_open_3 : IsOpen (⇑(sup_ideal_from_list (T.pullback_of_structure Y k' q g).boundary
                  (J.image (pullback_boundary_index_cast T Y k' q g))).subschemeι ⁻¹'
                ⋃₀ {C' : Set ↥Y | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
                    (J.image (pullback_boundary_index_cast T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
            (ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).comap g =
              ideal_sheaf_data_from_cover (T.pullback_of_structure Y k' q g).boundary
                (J.image (pullback_boundary_index_cast T Y k' q g))
                {C' : Set ↥Y | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
                    (J.image (pullback_boundary_index_cast T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_is_open_3
  boundary_chart_smooth_morphism : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ maximal_irreducible_components T.boundary J →
      ∀ base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        AlgebraicGeometry.Smooth ((ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).subschemeι ≫ T.stratum_inclusion)
  boundary_chart_satisfies_condition : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ maximal_irreducible_components T.boundary J →
      ∀ base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        locally_generated_by_chart T.stratum_inclusion (ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package) T.boundary
  torsion_boundary_map : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ maximal_irreducible_components T.boundary J →
      ∀ base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        (↑(ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).support : Set ↥T.scheme) = ⋃₀ 𝒞
  h_boundary_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
      locally_generated_by_chart T.stratum_inclusion Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (ideal_sheaf_data_ker_of_morphism π Z D).comap U'.ι * ((ideal_sheaf_data_comap π Z).comap U'.ι) ^ ε
  boundary_pullback_maps_to_boundary : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullback_of_structure Y k' q g).good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
            (J.image (pullback_boundary_index_cast T Y k' q g)) →
        ∃ C ∈ maximal_irreducible_components T.boundary J,
          Set.MapsTo (⇑g) C' C ∧
            ∀ (index_map_x : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_x C' → IsGenericPoint ξ C → g index_map_x = ξ
  boundary_lift_through_flat_map : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullback_of_structure Y k' q g).good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ maximal_irreducible_components T.boundary J →
        ∀ y : ↥Y, g y ∈ C →
          ∃ C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
              (J.image (pullback_boundary_index_cast T Y k' q g)),
            y ∈ C' ∧
              ∀ (index_map_x : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_x C' → IsGenericPoint ξ C → g index_map_x = ξ
  good_hypotheses_fn : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.stratum_inclusion = q →
      (T.pullback_structure Y q h).good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ maximal_irreducible_components (T.pullback_structure Y q h).boundary
            (J.image (specialized_pullback_boundary_index_cast T Y q h)) →
        ∃ C ∈ maximal_irreducible_components T.boundary J,
          Set.MapsTo (⇑h) C' C ∧
            ∀ (index_map_x : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_x C' → IsGenericPoint ξ C → h index_map_x = ξ
  boundary_theory : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.stratum_inclusion = q →
      (T.pullback_structure Y q h).good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ maximal_irreducible_components T.boundary J →
        ∀ y : ↥Y, h y ∈ C →
          ∃ C' ∈ maximal_irreducible_components (T.pullback_structure Y q h).boundary
              (J.image (specialized_pullback_boundary_index_cast T Y q h)),
            y ∈ C' ∧
              ∀ (index_map_x : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_x C' → IsGenericPoint ξ C → h index_map_x = ξ
  boundary_components_disjoint_ideal_sheaf_boundary_tower_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ J : Finset (Fin T.boundary.length),
      ∀ C ∈ maximal_irreducible_components T.boundary J, ∀ C' ∈ maximal_irreducible_components T.boundary J, C ≠ C' → Disjoint C C'
  boundary_components_finite : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ J : Finset (Fin T.boundary.length), (maximal_irreducible_components T.boundary J).Finite
  boundary_cover_subsupport_iff : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ maximal_irreducible_components T.boundary J →
      ∀ i : Fin T.boundary.length,
        (C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J)
  boundary_divisor_field : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J₀ : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ maximal_irreducible_components T.boundary J₀ →
      ∀ base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
        normalized_blowup π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) →
        ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥X'),
          C' ∈ maximal_irreducible_components
              (extend_ideal_sheaf_list π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)
              (J.image (extend_ideal_sheaf_list_index_cast π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)) →
          ∀ index_map_x : ↥X', IsGenericPoint index_map_x C' →
            index_map_x ∉ (ideal_sheaf_data_comap π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support ∧
              ∃ C ∈ maximal_irreducible_components T.boundary J, C ∉ 𝒞 ∧
                C' = closure ((⇑π ⁻¹' C) \
                    (↑(ideal_sheaf_data_comap π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support :
                      Set ↥X')) ∧
                  ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π index_map_x = ξ
  good_hyp_implies : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (s : T.ultrafilter_limit_homomorphism) (i : ℕ), i ≤ s.toblowup_sequence.length →
      scheme_dim (s.toblowup_sequence.blowup_sequence_term i) ≤ T.dim
  boundary_stratum_smooth : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((sup_ideal_from_list T.boundary J).subschemeι ≫ T.stratum_inclusion)
  torsion_hypothesis_map : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (s : T.ultrafilter_limit_homomorphism) (i : ℕ), i ≤ s.toblowup_sequence.length → (T.step_three s i).good_hypotheses
  torsion_good_hyp_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ I : T.scheme.IdealSheafData, gen_generic_preservation I →
      ∃ B : ℕ, ∀ x : ↥T.scheme, ideal_sheaf_order I x ≤ (B : ℕ∞)
  field_cond : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), normalized_blowup π Z →
      ∀ x' : ↥X', x' ∉ (ideal_sheaf_data_comap π Z).support →
        ∀ A : T.scheme.IdealSheafData, ideal_sheaf_order (A.comap π) x' = ideal_sheaf_order A (π x')
  boundary_divisor_value_one : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → ideal_sheaf_order D x = 1
  good_hyp_implies_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ maximal_irreducible_components T.boundary J →
      IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)
  boundary_theory_main : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ E' : List T.scheme.IdealSheafData, torsion_data.equivalent_non_top T.boundary E' →
      (T.set_boundary E').good_hypotheses

end ideal_sheaf_smooth_resolution

end

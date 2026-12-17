import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.ideal_sheaf_resolution_4
import Background.resolution_data_conditions
import Background.boundary_extension_prop
import Background.ideal_sheaf_cover_invariants
import Background.ideal_sheaf_sup_decomposition
import Background.krull_dim_triangulation
import Background.pullback_torsion_data
import Background.multiplicity_computation_comap
import Background.divisor_cover_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace boundary_divisor_structure_2

structure boundary_divisor_structure : Prop where
  boundary_chart_smooth_morphism :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ maximal_irreducible_components T.boundary J,
          ∀ (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).subschemeι ≫ T.stratum_inclusion)
  boundary_chart_satisfies_condition :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ maximal_irreducible_components T.boundary J,
          ∀ (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            locally_generated_by_chart T.stratum_inclusion (ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package) T.boundary
  h_boundary_2 :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
          locally_generated_by_chart T.stratum_inclusion Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
              ∀ D ∈ T.boundary,
                ∀ x' : ↥X',
                  ∃ (U' : X'.Opens) (ε : ℕ),
                    x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                        (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)
                          ⊆ (D.support : Set ↥T.scheme)) ∧
                      (D.comap π).comap U'.ι =
                        (ideal_sheaf_data_ker_of_morphism π Z D).comap U'.ι *
                          (ideal_sheaf_data_comap π Z).comap U'.ι ^ ε
  boundary_cover_subsupport_iff :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ maximal_irreducible_components T.boundary J,
          ∀ i : Fin T.boundary.length,
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
  boundary_divisor_field :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ maximal_irreducible_components T.boundary J₀,
          ∀ (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            normalized_blowup π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ maximal_irreducible_components
                    (extend_ideal_sheaf_list π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)
                    (Finset.image
                      (extend_ideal_sheaf_list_index_cast π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary) J),
                  ∀ index_map_2 : ↥X', IsGenericPoint index_map_2 C' →
                    index_map_2 ∉ (ideal_sheaf_data_comap π
                        (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support ∧
                      ∃ C ∈ maximal_irreducible_components T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((ideal_sheaf_data_comap π
                                (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π index_map_2 = ξ

theorem boundary_implies_weak_condition (h : boundary_divisor_structure.{u}) : resolution_data_conditions.{u} where
  h_boundary := krull_dim_boundary_bound.nonempty_boundary_card_lt_dim
  boundary_chart_smooth_morphism := h.boundary_chart_smooth_morphism
  boundary_chart_satisfies_condition := h.boundary_chart_satisfies_condition
  h_boundary_2 := h.h_boundary_2
  boundary_cover_subsupport_iff := h.boundary_cover_subsupport_iff
  boundary_divisor_field := h.boundary_divisor_field
  boundary_stratum_smooth := ideal_sheaf_sup_decomposition.boundary_stratum_smooth
  field_cond := fun T hT X' π Z hπ x' hx' A =>
    multiplicity_computation_via_comap T hT Z X' π hπ x' hx' A
  boundary_divisor_value_one := ideal_sheaf_sup_decomposition.boundary_divisor_value_one

end boundary_divisor_structure_2

namespace extended_boundary_divisor

structure boundary_divisor_structure : Prop extends boundary_divisor_structure_2.boundary_divisor_structure.{u} where
  torsion_good :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
          locally_generated_by_chart T.stratum_inclusion Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  is_maximal_irreducible_subset C' ((ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') →
                    ∃ (index_map_2 : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({index_map_2} : Set ↥X') ∧
                        index_map_2 ∉ (ideal_sheaf_data_comap π Z).support ∧
                          is_maximal_irreducible_subset C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π index_map_2} : Set ↥T.scheme)

theorem extended_boundary_implies_condition (h : boundary_divisor_structure.{u}) : boundary_extension_property.{u} where
  torsion_good := h.torsion_good
  monomial := boundary_divisor_structure_2.boundary_implies_weak_condition h.toboundary_divisor_structure

theorem spec_relation_preserved_under_truncation (h : boundary_divisor_structure.{u})
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : full_inductive_property (fun d => d ≤ n) A B) :
    tower_induction_hypothesis (fun d => d ≤ n) ((build_resolution_data hres).borel_apply_le A) A :=
  resolution_step_with_boundary
    (extended_boundary_implies_condition h) hres n A B hspec

end extended_boundary_divisor

end ideal_sheaf_smooth_resolution

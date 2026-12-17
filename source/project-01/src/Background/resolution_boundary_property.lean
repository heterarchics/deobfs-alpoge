import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_support
import Background.ideal_sheaf_localization_4
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.boundary_divisor_structure
import Background.resolution_data_conditions
import Background.ideal_sheaf_cover_invariants
import Background.toroidal_boundary_chart
import Background.prime_avoidance_sheaf
import Background.pullback_torsion_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace resolution_boundary_property

structure boundary_divisor_structure : Prop where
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
                  ∀ index_map_x : ↥X', IsGenericPoint index_map_x C' →
                    index_map_x ∉ (ideal_sheaf_data_comap π
                        (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support ∧
                      ∃ C ∈ maximal_irreducible_components T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((ideal_sheaf_data_comap π
                                (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π index_map_x = ξ
  torsion_good :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
          locally_generated_by_chart T.stratum_inclusion Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  is_maximal_irreducible_subset C' ((ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') →
                    ∃ (index_map_x : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({index_map_x} : Set ↥X') ∧
                        index_map_x ∉ (ideal_sheaf_data_comap π Z).support ∧
                          is_maximal_irreducible_subset C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π index_map_x} : Set ↥T.scheme)

theorem resolution_property_instance (h : boundary_divisor_structure.{u}) :
    extended_boundary_divisor.boundary_divisor_structure.{u} where
  boundary_chart_smooth_morphism := boundary_chart_stratification.boundary_chart_smooth_morphism
  boundary_chart_satisfies_condition := boundary_chart_stratification.boundary_chart_satisfies_condition
  h_boundary_2 := _root_.ideal_sheaf_smooth_resolution.boundary_ideal_local_factorization_smooth
  boundary_cover_subsupport_iff := _root_.ideal_sheaf_smooth_resolution.boundary_cover_subsupport_iff
  boundary_divisor_field := h.boundary_divisor_field
  torsion_good := h.torsion_good

theorem spec_relation_preserved_under_truncation (h : boundary_divisor_structure.{u})
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : full_inductive_property (fun d => d ≤ n) A B) :
    tower_induction_hypothesis (fun d => d ≤ n) ((build_resolution_data hres).borel_apply_le A) A :=
  extended_boundary_divisor.spec_relation_preserved_under_truncation
    (resolution_property_instance h) hres n A B hspec

end resolution_boundary_property

end ideal_sheaf_smooth_resolution

end

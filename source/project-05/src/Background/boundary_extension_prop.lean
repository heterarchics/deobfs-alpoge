import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_restriction_2
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.ideal_order_pullback_bound
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.resolution_data_conditions
import Background.pullback_torsion_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_support_bound :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
          locally_generated_by_chart T.stratum_inclusion Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, ideal_sheaf_order J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    ideal_sheaf_data_comap π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (ideal_sheaf_data_comap π Z).support, ideal_sheaf_order J' x' ≤ (c : ℕ∞) := by
  intro T hT Z h_extra_12 h_covering_6 X' π hπ J c left_kernel_of_one_minus_eps J' hJ' x' hx'
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.smooth
  have hN : AlgebraicGeometry.IsNoetherian T.scheme := hT.noetherian_scheme_from_condition
  have h_shift_integrality : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have h_locally_noetherian_4 : AlgebraicGeometry.IsLocallyNoetherian X' :=
    locally_noetherian_of_property π Z hπ
  have hsub : (Z.support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set J c := by
    intro x hx
    exact (ideal_sheaf_vanishing_set_mem J c x).2 (left_kernel_of_one_minus_eps x hx).ge
  have hI : J ≤ Z ^ c :=
    smooth_ideal_power_from_list T.stratum_inclusion Z J T.boundary h_covering_6 c hsub
  have h_ideal_eq_8 : J' = integral_closure_ideal_ideal_sheaf_smooth_resolution π Z J c hπ hI :=
    integral_closure_unique π Z J c hπ hI J' hJ'
  rw [h_ideal_eq_8]
  refine pullback_order_bound_at_point T.base T.stratum_inclusion π Z T.boundary
    h_covering_6 hπ J c hI x' ?_
  have h1 : π x' ∈ (Z.support : Set ↥T.scheme) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.1
      (by rw [← ideal_sheaf_data_comap_eq π Z]; exact hx')
  exact le_of_eq (left_kernel_of_one_minus_eps _ h1)

structure boundary_extension_property : Prop where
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
  monomial : resolution_data_conditions.{u}

theorem monomial_factorization_conditions.boundary_property_implies_main (h : boundary_extension_property.{u}) :
    monomial_factorization_conditions.{u} where
  good_hyp_impl := ideal_sheaf_support_bound
  torsion_good := h.torsion_good
  monomial := h.monomial

theorem resolution_step_with_boundary
    (h : boundary_extension_property.{u}) (hres : existence_of_factorization_through_closed_immersion.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : full_inductive_property (fun d => d ≤ n) A B) :
    tower_induction_hypothesis (fun d => d ≤ n) ((build_resolution_data hres).borel_apply_le A) A :=
  resolution_preserves_specialization_bound
    (monomial_factorization_conditions.boundary_property_implies_main h) hres n A B hspec

end ideal_sheaf_smooth_resolution

end

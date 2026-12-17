import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_restriction_2
import Background.irreducible_generic_point
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_jacobian_3
import Background.stalk_ideal_germ
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.comap_subscheme_isomorphism
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.boundary_pair_structure
import Background.ideal_sheaf_resolution_4
import Background.ideal_sheaf_cover_invariants
import Background.ideal_sheaf_sup_decomposition
import Background.boundary_components
import Background.ideal_sheaf_pullback_6
import Background.pullback_torsion_data
import Background.cartier_divisor_ideal_sheaf
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_comap_preservation
import Background.ideal_sheaf_factorization
import Background.ideal_sheaf_stalk_bounds
import Background.divisor_cover_construction
import Background.ideal_sheaf_construction
import Background.generic_freeness_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.scheme_dim_invariant
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure resolution_data_conditions : Prop where
  h_boundary :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)),
        (maximal_irreducible_components T.boundary J).Nonempty → J.card < scheme_dim T.scheme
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
              ∀ D ∈ T.boundary, ∀ (x' : ↥X'),
                ∃ (U' : X'.Opens) (ε : ℕ),
                  x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                    (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                      (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme) ⊆
                        (D.support : Set ↥T.scheme)) ∧
                    (D.comap π).comap U'.ι =
                      (ideal_sheaf_data_ker_of_morphism π Z D).comap U'.ι *
                        (ideal_sheaf_data_comap π Z).comap U'.ι ^ ε
  boundary_cover_subsupport_iff :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ maximal_irreducible_components T.boundary J,
          ∀ (i : Fin T.boundary.length),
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
                  ∀ (index_map_2 : ↥X'), IsGenericPoint index_map_2 C' →
                    index_map_2 ∉ (ideal_sheaf_data_comap π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support ∧
                      ∃ C ∈ maximal_irreducible_components T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((ideal_sheaf_data_comap π
                                (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support :
                                  Set ↥X')) ∧
                            ∀ (ξ : ↥T.scheme), IsGenericPoint ξ C → π index_map_2 = ξ
  boundary_stratum_smooth :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (J : Finset (Fin T.boundary.length)),
        AlgebraicGeometry.Smooth ((sup_ideal_from_list T.boundary J).subschemeι ≫ T.stratum_inclusion)
  field_cond :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData),
        normalized_blowup π Z →
          ∀ x' ∉ (ideal_sheaf_data_comap π Z).support,
            ∀ (A : T.scheme.IdealSheafData), ideal_sheaf_order (A.comap π) x' = ideal_sheaf_order A (π x')
  boundary_divisor_value_one :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ D ∈ T.boundary, ∀ x ∈ D.support, ideal_sheaf_order D x = 1

theorem resolution_data_conditions_implies_weaker (hR : resolution_data_conditions.{u}) :
    boundary_theory_class.{u} where
  h_boundary := hR.h_boundary
  flat_boundary_ideal_pullback := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 base_result_concludes_main_package
    exact ideal_sheaf_smooth_resolution.flat_boundary_ideal_pullback T hT Y k' q g hT' J 𝒞 h𝒞 base_result_concludes_main_package
  boundary_chart_smooth_morphism := hR.boundary_chart_smooth_morphism
  boundary_chart_satisfies_condition := hR.boundary_chart_satisfies_condition
  torsion_boundary_map := by
    intro T hT J 𝒞 h𝒞 base_result_concludes_main_package
    exact ideal_sheaf_smooth_resolution.boundary_section_support_eq_union T hT J 𝒞 h𝒞 base_result_concludes_main_package
  h_boundary_2 := hR.h_boundary_2
  boundary_pullback_maps_to_boundary := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact ideal_sheaf_smooth_resolution.boundary_pullback_maps_to_boundary T hT Y k' q g hT' J C' hC'
  boundary_lift_through_flat_map := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact ideal_sheaf_smooth_resolution.boundary_lift_through_flat_map T hT Y k' q g hT' J C hC y hy
  good_hypotheses_fn := by
    intro T hT Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullback_of_structure Y T.base q h).good_hypotheses := by
      rw [torsion_data.pullback_with_base_field_eq_specialized]
      exact hV
    have e : pullback_boundary_index_cast T Y T.base q h = specialized_pullback_boundary_index_cast T Y q h := by
      funext j
      apply Fin.ext
      rw [pullback_boundary_index_cast_val, specialized_pullback_boundary_index_cast_val]
    have hC'' : C' ∈ maximal_irreducible_components (T.pullback_of_structure Y T.base q h).boundary
        (Finset.image (pullback_boundary_index_cast T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact ideal_sheaf_smooth_resolution.boundary_pullback_maps_to_boundary T hT Y T.base q h hV' J C' hC''
  boundary_theory := by
    intro T hT Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullback_of_structure Y T.base q h).good_hypotheses := by
      rw [torsion_data.pullback_with_base_field_eq_specialized]
      exact hV
    have e : pullback_boundary_index_cast T Y T.base q h = specialized_pullback_boundary_index_cast T Y q h := by
      funext j
      apply Fin.ext
      rw [pullback_boundary_index_cast_val, specialized_pullback_boundary_index_cast_val]
    obtain ⟨C', h_gen, h_intro_var_39, hgen⟩ :=
      ideal_sheaf_smooth_resolution.boundary_lift_through_flat_map T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, h_intro_var_39, hgen⟩
    rw [← e]
    exact h_gen
  boundary_components_disjoint_ideal_sheaf_boundary_tower_2 := by
    intro T hT J C hC C' hC' kernel_nonzero
    exact ideal_sheaf_smooth_resolution.boundary_components_distinct_disjoint T J (hR.boundary_stratum_smooth T hT J) C C' hC hC' kernel_nonzero
  boundary_components_finite := by
    intro T hT J
    exact ideal_sheaf_smooth_resolution.boundary_components_finite T hT J
  boundary_cover_subsupport_iff := hR.boundary_cover_subsupport_iff
  boundary_divisor_field := hR.boundary_divisor_field
  good_hyp_implies := by
    intro T hT s i hi
    have h := torsion_data.tower_succ_dim_le ideal_sheaf_smooth_resolution.holds_ideal_sheaf_smooth_resolution_2 hT s i hi
    rwa [torsion_data.tower_succ_dim_eq] at h
  boundary_stratum_smooth := hR.boundary_stratum_smooth
  torsion_hypothesis_map := by
    intro T hT s i hi
    exact torsion_data.good_hypotheses.step_three ideal_sheaf_smooth_resolution.generic_freeness_condition_holds hT s i hi
  torsion_good_hyp_2 := by
    intro T hT I hI
    exact ideal_sheaf_smooth_resolution.stalk_bounded_under_condition T hT I hI
  field_cond := hR.field_cond
  boundary_divisor_value_one := hR.boundary_divisor_value_one
  good_hyp_implies_2 := by
    intro T hT J 𝒞 h𝒞
    exact ideal_sheaf_smooth_resolution.boundary_components_union_preimage_open T hT J (hR.boundary_stratum_smooth T hT J) 𝒞 h𝒞
  boundary_theory_main := by
    intro T hT E' hE
    apply torsion_data.trivial_instance_boundary_preservation <;> assumption

structure monomial_factorization_conditions : Prop where
  good_hyp_impl :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
          locally_generated_by_chart T.stratum_inclusion Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, ideal_sheaf_order J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    ideal_sheaf_data_comap π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (ideal_sheaf_data_comap π Z).support, ideal_sheaf_order J' x' ≤ (c : ℕ∞)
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

theorem monomial_conditions_implies_weaker (hR : monomial_factorization_conditions.{u}) : boundary_pair_structure.{u} where
  inductive_hypothesis_main_statement := ideal_sheaf_smooth_resolution.inductive_hypothesis_main_statement
  torsion_good_hyp := by
    intro T hT Z h_extra_12 h_covering_6 X' π hπ J c add_order_eq_n J' pred_trace C' hC'
    have := hT.charZero
    have := hT.smooth
    have := hT.noetherian_scheme_from_condition
    have := ideal_sheaf_smooth_resolution.locally_noetherian_of_property π Z hπ
    refine ideal_sheaf_smooth_resolution.minimal_support_not_contained T.stratum_inclusion Z T.boundary h_covering_6 π hπ
      J c add_order_eq_n J' pred_trace C' hC'.1 hC'.2.1 ?_
    intro S hirr hsub hsup
    exact hC'.2.2 S hirr hsup hsub
  torsion_good_implies := by
    intro T hT L hL ps_eq_z f I y
    have := hT.charZero
    have := hT.smooth
    exact ideal_sheaf_smooth_resolution.support_val_comap T.stratum_inclusion (CommRingCat.ofHom f) I y
  good_hyp_impl := hR.good_hyp_impl
  torsion_good_hypotheses_2 := by
    intro T hT L hL ps_eq_z f hV M N hs
    exact ideal_sheaf_smooth_resolution.preserved_under_flat_comap
      (CategoryTheory.Limits.pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) hs
  h_torsion_prop := by
    intro T hT Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq hV M N hs
    exact ideal_sheaf_smooth_resolution.preserved_under_smooth_comap h hs
  h_torsion := by
    intro T hT
    have := hT.charZero
    have := hT.smooth
    have := hT.locally_finite_type_13
    have := hT.quasi_compact_hyp
    have := hT.noetherian_scheme_from_condition
    exact ideal_sheaf_smooth_resolution.smooth_quotient_ideal_existence T.stratum_inclusion T.boundary hT.tale_covering_3 T.ideal
      hT.generic_preservation_2
  good_hyp_implication := by
    intro T hT M N M' N' hs hs'
    have := hT.charZero
    have := hT.smooth
    have := hT.locally_finite_type_13
    have := hT.quasi_compact_hyp
    have := hT.noetherian_scheme_from_condition
    exact ideal_sheaf_smooth_resolution.splitting_unique T.stratum_inclusion T.boundary hT.tale_covering_3
      hT.generic_preservation_2 hs hs'
  torsion_good := hR.torsion_good
  boundary_theory_cls := resolution_data_conditions_implies_weaker hR.monomial

theorem resolution_preserves_specialization_bound (hR : monomial_factorization_conditions.{u})
    (hres : existence_of_factorization_through_closed_immersion.{u}) (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : full_inductive_property (fun d => d ≤ n) A B) :
    tower_induction_hypothesis (fun d => d ≤ n) ((build_resolution_data hres).borel_apply_le A) A :=
  ideal_sheaf_resolution_main.spec_relation_preserved_under_truncation (monomial_conditions_implies_weaker hR) hres n A B hspec

end ideal_sheaf_smooth_resolution

end

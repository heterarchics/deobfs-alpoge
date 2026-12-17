import Mathlib
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.center_pullback_lift
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.fiber_product_scheme_iso
import Background.boundary_pair_structure
import Background.mmp_flip_certificate
import Background.flat_boundary_compatibility
import Background.tower_ordering_stratification
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_validity
import Background.tow_structure_preserved
import Background.smooth_ideal_multiplicity
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_induction
import Background.ideal_sheaf_construction
import Background.concat_diagram_scheme
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_resolution_main

private theorem main_hypothesis_implies_conclusion_ideal_sheaf_resolution_main (hG : boundary_pair_structure.{u}) :
    ideal_sheaf_comap_eval_condition.{u} := by
  intro T hT L _ _ f B b pB h_not_in_ball bounded_rational_matrix_lie_algebra_height_and_submodule EB h_equivariant_perm Q a b' hpb A y
  subst h_not_in_ball
  have hQ : IsPullback
      (Limits.pullback.fst b (Limits.pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
      (Limits.pullback.snd b (Limits.pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))) b
      (Limits.pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) :=
    IsPullback.of_hasPullback _ _
  let E : Q ≅ Limits.pullback (b ≫ T.stratum_inclusion) (spec_map_of_field_hom T.base L f) :=
    hpb.isoIsPullback B (Limits.pullback T.stratum_inclusion (spec_map_of_field_hom T.base L f)) hQ ≪≫
      Limits.pullbackRightPullbackFstIso T.stratum_inclusion (spec_map_of_field_hom T.base L f) b
  have he : E.hom ≫ Limits.pullback.fst (b ≫ T.stratum_inclusion) (spec_map_of_field_hom T.base L f) = a := by
    simp [E, Iso.trans_hom]
  have hcomp : A.comap a =
      (A.comap
        (Limits.pullback.fst (b ≫ T.stratum_inclusion) (spec_map_of_field_hom T.base L f))).comap E.hom := by
    rw [← he]
    simp [Scheme.IdealSheafData.comap_comp]
  have h1 : ideal_sheaf_order (A.comap a) y
      = ideal_sheaf_order (A.comap (Limits.pullback.fst (b ≫ T.stratum_inclusion) (spec_map_of_field_hom T.base L f)))
          (E.hom.base y) := by
    rw [hcomp]
    exact ideal_sheaf_smooth_resolution.ideal_sheaf_comap_iso_ideal_sheaf_smooth_resolution E.hom _ y
  have h2 := hG.torsion_good_implies
    (torsion_data.mk T.base B (b ≫ T.stratum_inclusion) bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB) h_equivariant_perm L f A (E.hom.base y)
  have h3 : ideal_sheaf_order A
      ((Limits.pullback.fst (b ≫ T.stratum_inclusion) (spec_map_of_field_hom T.base L f)).base (E.hom.base y))
      = ideal_sheaf_order A (a y) := by
    rw [← he]
    simp
  exact h1.trans (h2.trans h3)

theorem invariant_implies_property (hG : boundary_pair_structure.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) : certificate_structure hinv := by
  have h := induction_wrapper_for_predicate_on_naturals hG.boundary_theory_cls hinv
      (main_hypothesis_implies_conclusion_ideal_sheaf_resolution_main hG) (fun _ => True)
  exact
    { cert := fun T hTm i hi => h.cert T hTm trivial i hi
      center_nonempty := fun T hTm i hi => h.center_nonempty T hTm trivial i hi
      ideal_sheaf_construction_has_property := fun T hTm => h.ideal_sheaf_construction_has_property T hTm trivial
      h_valid_tower := fun T hTm hc => h.h_valid_tower T hTm trivial hc }

theorem invariant_resolution_step (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B) :
    tower_induction_hypothesis (fun d => d ≤ n) (fun T => resolution_main_result hinv T (restrict_to_bounded_dim T A)) A := by
  have h_nat_degree_bound_2 : certificate_structure hinv := invariant_implies_property hG hinv
  refine
    { cert := fun T hT hdim i hi => flip_center_certificate hG hinv h_nat_degree_bound_2 hspec hT hdim i hi
      inductive_step := fun T hT hdim hE add_order_eq_n =>
        truncated_stratification_ordering hG hinv h_nat_degree_bound_2 hspec hT hdim hE add_order_eq_n
      center_nonempty := fun T hT hdim i hi =>
        flip_center_nonempty hG hinv h_nat_degree_bound_2 hspec hT hdim i hi
      ideal_sheaf_construction_has_property := fun T hT hdim => flip_sequence_valid hG hinv h_nat_degree_bound_2 hspec hT hdim
      h_valid_tower := fun T hT hdim hc =>
        flip_length_zero hinv T A hc
      base_change := ?_
      inductive_step_4 := ?_
      inductive_step_bound := ?_
      h_inductive_step_5 := ?_ }
  · intro T hT hdim L _ _ f E' hE hT' dim_formula
    exact morphism_property_for_transformed_tower hG hinv n A B hspec T hT hdim L
      (fiber_product_second_projection T L f) (fiber_product_first_projection T L f) E' hE.symm hT' dim_formula
      (bounded_dim_fiber_property_with_threshold hG hinv n A B hspec T hT hdim L f)
  · intro T hT hdim L _ _ f E' hE hT' dim_formula
    have hp := morphism_property_for_transformed_tower hG hinv n A B hspec T hT hdim L
      (fiber_product_second_projection T L f) (fiber_product_first_projection T L f) E' hE.symm hT' dim_formula
      (bounded_dim_fiber_property_with_threshold hG hinv n A B hspec T hT hdim L f)
    have hsurj : AlgebraicGeometry.Surjective (fiber_product_first_projection T L f) :=
      surjective_pullback_fst_field_morphism T.base L f T.scheme T.stratum_inclusion
    exact hp.lift_implies_equivalence_under_surjective fun i hi =>
      (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
        (flip_center_nonempty hG hinv h_nat_degree_bound_2 hspec hT hdim i hi)
  · intro T hT hdim Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' hE hT' dim_formula
    have := aeval_homogeneous_scaling_span_integrality_transcendence
    exact morphism_property_for_transformed_tower hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' dim_formula (main_result_ideal_sheaf_smooth_resolution_3 hG hinv n A B hspec T hT hdim h q hq)
  · intro T hT hdim Y q h aeval_homogeneous_scaling_span_integrality_transcendence hsurj hq E' hE hT' dim_formula
    have := aeval_homogeneous_scaling_span_integrality_transcendence
    have := hsurj
    have hp := morphism_property_for_transformed_tower hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' dim_formula (main_result_ideal_sheaf_smooth_resolution_3 hG hinv n A B hspec T hT hdim h q hq)
    exact hp.lift_implies_equivalence_under_surjective fun i hi =>
      (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
        (flip_center_nonempty hG hinv h_nat_degree_bound_2 hspec hT hdim i hi)

theorem spec_relation_preserved_under_truncation (hG : boundary_pair_structure.{u})
    (hres : existence_of_factorization_through_closed_immersion.{u}) (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : full_inductive_property (fun d => d ≤ n) A B) :
    tower_induction_hypothesis (fun d => d ≤ n) ((build_resolution_data hres).borel_apply_le A) A :=
  invariant_resolution_step hG ideal_sheaf_data_compat_instance n A B hspec

end ideal_sheaf_resolution_main

end ideal_sheaf_smooth_resolution

end

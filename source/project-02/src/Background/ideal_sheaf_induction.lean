import Mathlib
import Background.stalk_ideal_germ
import Background.center_pullback_lift
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.boundary_ideal_tower_data
import Background.ideal_sheaf_local_span
import Background.shift_tower_structure
import Background.flat_morphism_tower
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_construction
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace ideal_sheaf_smooth_resolution

def ideal_sheaf_comap_eval_condition : Prop :=
  ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.stratum_inclusion = pB →
      ∀ (bounded_rational_matrix_lie_algebra_height_and_submodule : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@torsion_data.mk T.base T.instField B pB bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB).good_hypotheses →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.stratum_inclusion (spec_map_of_field_hom T.base L f)),
          IsPullback a b' b (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) →
          ∀ (A : B.IdealSheafData) (y : ↥Q), ideal_sheaf_order (A.comap a) y = ideal_sheaf_order A (a y)

instance surjective_pullback_fst_field_morphism (k L : Type u) [Field k] [Field L]
    (f : k →+* L) (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.Surjective (pullback.fst p (spec_map_of_field_hom k L f)) :=
  inferInstance

private theorem inductive_step_to_relation (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u})
    (add_order_eq_n : ideal_sheaf_comap_eval_condition.{u}) (T : torsion_data.{u})
    (hT : ideal_sheaf_list_equivalence.valid_triple T) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E')
    (hT' : ideal_sheaf_list_equivalence.valid_triple ((T.base_change_along_field_ext L f).set_boundary E')) :
    stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (resolve_structure_from_data hinv ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence
      (resolve_structure_from_data hinv T).toblowup_sequence := by
  have : AlgebraicGeometry.Flat (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) :=
    inferInstance
  have h_base_change_4 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.stratum_inclusion = pB →
      ∀ (bounded_rational_matrix_lie_algebra_height_and_submodule : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@torsion_data.mk T.base T.instField B pB bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB).good_hypotheses →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.stratum_inclusion (spec_map_of_field_hom T.base L f)),
          IsPullback a b' b (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_sheaf_order (A.comap a) z = ideal_sheaf_order A (a z) :=
    add_order_eq_n T hT.valid L f
  exact tower_flat_morphism_pullback h_boundary_class hinv T
    (pullback T.stratum_inclusion (spec_map_of_field_hom T.base L f)) L
    (pullback.snd T.stratum_inclusion (spec_map_of_field_hom T.base L f))
    (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) E' hT hE.symm hT' h_base_change_4

theorem induction_wrapper_for_predicate_on_naturals
    (h_boundary_class : boundary_theory_class.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (add_order_eq_n : ideal_sheaf_comap_eval_condition.{u}) (P : ℕ → Prop) :
    ideal_sheaf_list_equivalence.tower_data_axioms P (resolve_structure_from_data hinv) := by
  have h_iterate_succ := tower_construction_satisfies_validity h_boundary_class hinv
  have kernel_nonzero : ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i : ℕ, i < (resolve_structure_from_data hinv T).length →
        (resolve_structure_from_data hinv T).center i ≠ ⊤ := fun T hT i hi =>
    (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
      (center_support_nonempty h_boundary_class hinv T hT i hi)
  refine
    { tower_data := fun T hT _ => h_iterate_succ.tower_data T hT
      cert := fun T hT _ => h_iterate_succ.cert T hT
      base_change := ?_
      inductive_step_4 := ?_
      center_eq := fun T hT _ => h_iterate_succ.center_eq T hT
      w_tower_axiom := fun T hT _ => h_iterate_succ.w_tower_axiom T hT
      power_bound_by_two_pow_size := fun T hT _ => h_iterate_succ.power_bound_by_two_pow_size T hT
      tower_data_2 := fun T hT _ => h_iterate_succ.tower_data_2 T hT
      center_nonempty := fun T hT _ => h_iterate_succ.center_nonempty T hT
      ideal_sheaf_construction_has_property := fun T hT _ => h_iterate_succ.ideal_sheaf_construction_has_property T hT
      inductive_step_bound := ?_
      h_inductive_step_5 := ?_
      h_valid_tower := fun T hT _ => h_iterate_succ.h_valid_tower T hT }
  · intro T hT _ L instL h_measure_2 f E' hE hT' _
    exact inductive_step_to_relation h_boundary_class hinv add_order_eq_n T hT L f E' hE hT'
  · intro T hT _ L instL h_measure_2 f E' hE hT' _
    exact (inductive_step_to_relation h_boundary_class hinv add_order_eq_n T hT L f E' hE
      hT').lift_implies_equivalence_under_surjective (kernel_nonzero T hT)
  · intro T hT _ Y q h h_intro_vars_2 hq E' hE hT' _
    exact smooth_tangential_constructibility h_boundary_class hinv T hT Y q h hq E' hE hT'
  · intro T hT _ Y q h h_intro_vars_2 h_error_bound hq E' hE hT' _
    exact (smooth_tangential_constructibility h_boundary_class hinv T hT Y q h hq E' hE
      hT').lift_implies_equivalence_under_surjective (kernel_nonzero T hT)

end ideal_sheaf_smooth_resolution

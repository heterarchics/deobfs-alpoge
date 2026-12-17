import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_conditions_2
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.tower_morphism_descent
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace blowup_boundary_convergence

@[reducible] def constant_family_selector (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T : torsion_data.{u}) :
    ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.tower_data_type :=
  fun S _ j => A j S

noncomputable def apply_inverse_to_family (hinv : ideal_sheaf_data_compat_class.{u}) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    uniform_family_type_ideal_sheaf_smooth_resolution.{u} :=
  fun T => divisor_cover_construction.node_preimage_positions hinv T (constant_family_selector A T)

@[simp] theorem apply_inverse_to_family_unfold (hinv : ideal_sheaf_data_compat_class.{u}) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (T : torsion_data.{u}) :
    apply_inverse_to_family hinv A T = divisor_cover_construction.node_preimage_positions hinv T (constant_family_selector A T) := rfl

structure valid_induction_hypothesis (P : ℕ → Prop) (T : torsion_data.{u}) : Prop where
  dim_bound : P T.dim
  invariant_preservation_second : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)
  vanishing_set_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty
  valid : T.good_hypotheses

theorem valid_induction_hypothesis.multiplicity_set_nonempty {P : ℕ → Prop} {T : torsion_data.{u}} (h : valid_induction_hypothesis P T) :
    ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅ :=
  h.vanishing_set_nonempty.ne_empty

def pointwise_open_immersion {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)

noncomputable abbrev construct_resolution_data (hinv : ideal_sheaf_data_compat_class.{u}) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    deformation_data_ideal_sheaf_smooth_resolution (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion
      (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).ideal (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).mult
      (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).boundary :=
  atlas_tower_lift_construction.pullback_state T frame_derivative_formula hinv (constant_family_selector A T)

structure inductive_hypothesis_for_resolution (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  boundary_centers_not_top : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T),
    ∀ i < (construct_resolution_data hinv A T h.valid).length,
      (construct_resolution_data hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T), T.mult = 1 →
    ∀ i < (construct_resolution_data hinv A T h.valid).length,
      ideal_sheaf_relation_aux ((construct_resolution_data hinv A T h.valid).to_ideal_sheaf_data.blowup_sequence_term i)
        ((construct_resolution_data hinv A T h.valid).to_ideal_sheaf_data.stratum_inclusion i ≫
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
        ((construct_resolution_data hinv A T h.valid).to_ideal_sheaf_data.ideal i) 1
        ((construct_resolution_data hinv A T h.valid).to_ideal_sheaf_data.boundary_support_union i)
        ((construct_resolution_data hinv A T h.valid).to_ideal_sheaf_data.center i)
  bounded_coefficient_condition : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T),
    ∃ d : scheme_tower T.scheme,
      morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
        (construct_resolution_data hinv A T h.valid).toscheme_tower.to_sphereLike d.to_sphereLike
  exists_derivations_with_range_and_nonvanishing_conditions : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.stratum_inclusion = q →
      ideal_sheaf_smooth_over_field T.stratum_inclusion (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).good_hypotheses →
      T.ideal = pushforward_ideal e J →
      morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
        (construct_resolution_data hinv A T h.valid).toscheme_tower.to_sphereLike
        (A 0 (T.set_boundary [Scheme.Hom.ker e])).toblowup_sequence
  ideal_sheaf_construction_has_property : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T),
    ideal_sheaf_vanishing_set ((construct_resolution_data hinv A T h.valid).ideal (construct_resolution_data hinv A T h.valid).length)
      (atlas_tower_lift_construction.multiplicity_index T) = ∅

structure resolution_inductive_statement (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  resolution_hypothesis_7 : smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_2.{u}
  resolution_stmt : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      pointwise_open_immersion g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      ideal_sheaf_relation_aux W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      ideal_sheaf_relation_aux W p N μ Mem Z
  base_change : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
      ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses →
      P ((T.base_change_along_field_ext L f).set_boundary E').dim →
      (∀ x : ↥((T.base_change_along_field_ext L f).set_boundary E').scheme,
        ideal_sheaf_order ((T.base_change_along_field_ext L f).set_boundary E').ideal x ≤ (T.mult : ℕ∞)) →
      stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
        (apply_inverse_to_family hinv A ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence
        (apply_inverse_to_family hinv A T).toblowup_sequence
  inductive_step_4 : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
      ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses →
      P ((T.base_change_along_field_ext L f).set_boundary E').dim →
      (∀ x : ↥((T.base_change_along_field_ext L f).set_boundary E').scheme,
        ideal_sheaf_order ((T.base_change_along_field_ext L f).set_boundary E').ideal x ≤ (T.mult : ℕ∞)) →
      morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
        (apply_inverse_to_family hinv A ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence
        (apply_inverse_to_family hinv A T).toblowup_sequence
  resolution_statement : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) (d : scheme_tower T.scheme)
      (D : morphism_of_tower_data (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
        (construct_resolution_data hinv A T h.valid).to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
      (i : ℕ) (hi : i ≤ (construct_resolution_data hinv A T h.valid).length),
      pointwise_open_immersion
        (D.comp i ((construct_resolution_data hinv A T h.valid).length_le_underlying hi))
  resolution_inductive_stmt : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) (d : scheme_tower T.scheme),
      morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
        (construct_resolution_data hinv A T h.valid).toscheme_tower.to_sphereLike d.to_sphereLike →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (construct_resolution_data hinv A T h.valid).length,
        IsLocallyNoetherian ((construct_resolution_data hinv A T h.valid).obj i))
  tower_satisfies_condition_tower_step_data_construction : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) (d : scheme_tower T.scheme),
      morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
        (construct_resolution_data hinv A T h.valid).toscheme_tower.to_sphereLike d.to_sphereLike →
      d.tower_conditions T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid)
        (atlas_tower_lift_construction.multiplicity_index T) T.boundary
  inductive_step_3 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (d : scheme_tower T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.tower_conditions T.stratum_inclusion I m (divisor_cover_construction.remove_top_boundary T).boundary →
      d.tower_conditions T.stratum_inclusion I m T.boundary
  order_le : ∀ T : torsion_data.{u}, T.good_hypotheses →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.tower_data_type) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.toblowup_sequence.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (T.mult : ℕ∞)
  inductive_step_bound : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.stratum_inclusion = q →
    ∀ E' : List Y.IdealSheafData,
      torsion_data.equivalent_non_top (T.pullback_structure Y q g).boundary E' →
      ((T.pullback_structure Y q g).set_boundary E').good_hypotheses →
      P ((T.pullback_structure Y q g).set_boundary E').dim →
      (∀ x : ↥((T.pullback_structure Y q g).set_boundary E').scheme,
        ideal_sheaf_order ((T.pullback_structure Y q g).set_boundary E').ideal x ≤ (T.mult : ℕ∞)) →
      stratification_lift g
        (apply_inverse_to_family hinv A ((T.pullback_structure Y q g).set_boundary E')).toblowup_sequence
        (apply_inverse_to_family hinv A T).toblowup_sequence
  h_inductive_step_5 : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.stratum_inclusion = q →
    ∀ E' : List Y.IdealSheafData,
      torsion_data.equivalent_non_top (T.pullback_structure Y q g).boundary E' →
      ((T.pullback_structure Y q g).set_boundary E').good_hypotheses →
      P ((T.pullback_structure Y q g).set_boundary E').dim →
      (∀ x : ↥((T.pullback_structure Y q g).set_boundary E').scheme,
        ideal_sheaf_order ((T.pullback_structure Y q g).set_boundary E').ideal x ≤ (T.mult : ℕ∞)) →
      morphism_respects_complexes g
        (apply_inverse_to_family hinv A ((T.pullback_structure Y q g).set_boundary E')).toblowup_sequence
        (apply_inverse_to_family hinv A T).toblowup_sequence
  inductive_step_2 : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T),
      AlgebraicGeometry.Flat (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
  surjectivity_from_divisor_existence : ∀ (T : torsion_data.{u}) (h : valid_induction_hypothesis P T),
      AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
  torsion_good_implies_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.stratum_inclusion = q →
    ∀ J : Y.IdealSheafData, (T.subst Y q J ([] : List Y.IdealSheafData)).good_hypotheses →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion) (pushforward_ideal ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).good_hypotheses ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion) (pushforward_ideal ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).dim =
        (T.subst Y q J ([] : List Y.IdealSheafData)).dim
  mult_one_case : ∀ (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses), T.mult = 1 →
      atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula = T.ideal
  good_hyp_preserved : ∀ T : torsion_data.{u}, T.good_hypotheses → (divisor_cover_construction.remove_top_boundary T).good_hypotheses
  h_resolution_step_2 : ∀ T : torsion_data.{u}, T.good_hypotheses → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.stratum_inclusion = q →
      ideal_sheaf_smooth_over_field T.stratum_inclusion (Scheme.Hom.ker e) →
      (T.set_boundary [Scheme.Hom.ker e]).good_hypotheses

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution

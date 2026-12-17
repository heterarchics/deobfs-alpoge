import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.smooth_morphism_conditions
import Background.stalk_ideal_germ
import Background.scheme_tower_limits
import Background.noetherian_affine_morphisms
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.krull_dimension_properties
import Background.ideal_sheaf_pullback_tower
import Background.surjectivity_divisor_map
import Background.ideal_sheaf_pullback_iso
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.scheme_cover_open_immersion
import Background.resolution_singularity_inductive
import Background.tower_morphism_descent
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace blowup_boundary_convergence

variable (hinv : ideal_sheaf_data_compat_class) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
variable {P : ℕ → Prop}

theorem unit_mult_ideal_eq_original (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) (hm : T.mult = 1) :
    atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula = T.ideal := by
  have := frame_derivative_formula.charZero
  have := frame_derivative_formula.locally_finite_type_13
  have := frame_derivative_formula.smooth
  simp only [atlas_tower_lift_construction.ideal_sup_weighted_product, hm, ideal_sheaf_smooth_resolution.optimal_ideal_sheaf_unfold, ideal_sheaf_smooth_resolution.factorial_times_lcm_one_eq_one,
    ideal_sheaf_smooth_resolution.multiplicity_bound_one_one]

theorem valid_construction_is_flat (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) :
    AlgebraicGeometry.Flat (atlas_tower_lift_construction.atlas_transition_morphism T h.valid) :=
  atlas_tower_lift_construction.atlas_transition_flat T h.valid

private theorem modified_ideal_krull_bound (htune : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u})
    (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses)
    (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (kernel_nonzero : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) :
    ∀ x : ↥T.scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula) x ≤ ((atlas_tower_lift_construction.multiplicity_index T : ℕ) : ℕ∞) := by
  have := frame_derivative_formula.charZero
  have := frame_derivative_formula.smooth
  have := frame_derivative_formula.locally_finite_type_13
  have hmax : ideal_sheaf_bounded_and_nonvanishing T.ideal T.mult :=
    ⟨(ideal_sheaf_bounded_by_iff T.ideal T.mult).mpr add_order_eq_n, kernel_nonzero⟩
  have v_le_bound_expr := htune.invariant_preservation_property_proof.invariant_preservation_second T.base T.scheme T.stratum_inclusion
    T.ideal T.mult frame_derivative_formula.one_le_mult hmax (factorial_times_lcm T.mult) (mult_positive T.mult)
  have he0 : atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula = optimal_ideal_sheaf T.base T.stratum_inclusion T.ideal T.mult := rfl
  have he : atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula
      = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 T.base T.stratum_inclusion T.ideal T.mult (factorial_times_lcm T.mult) := by
    rw [he0, optimal_ideal_sheaf_unfold]
  have hm : atlas_tower_lift_construction.multiplicity_index T = factorial_times_lcm T.mult := rfl
  intro x
  rw [he, hm]
  exact (ideal_sheaf_bounded_by_iff _ _).mp v_le_bound_expr x

theorem valid_construction_is_surjective (htune : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u}) (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) :
    AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism T h.valid) :=
  atlas_tower_lift_construction.surjectivity_from_divisor_existence T h.valid
    (open_cover_pullback.exists_divisor_for_bounded_ideal T h.valid
      (modified_ideal_krull_bound htune T h.valid h.invariant_preservation_second h.vanishing_set_nonempty))

theorem pointwise_open_immersion.admissible_composed_with_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryTheory.IsIso g] (hf : pointwise_open_immersion f) :
    pointwise_open_immersion (f ≫ g) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hf x
  have := hU
  refine ⟨U, hxU, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem pointwise_open_immersion.property_composed_with_iso_left {X Y Z : Scheme.{u}} (f : X ⟶ Y) [CategoryTheory.IsIso f]
    (g : Y ⟶ Z) (hg : pointwise_open_immersion g) :
    pointwise_open_immersion (f ≫ g) := by
  have hsurj : Function.Surjective ⇑f.base := by
    intro y
    refine ⟨(CategoryTheory.inv f).base y, ?_⟩
    exact congrArg (fun m : Y ⟶ Y => m.base y) (CategoryTheory.IsIso.inv_hom_id f)
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base = Set.range U.ι.base := by
    have h1 : Set.range ⇑((f ⁻¹ᵁ U).ι ≫ f).base
        = Set.range (⇑f.base ∘ ⇑(f ⁻¹ᵁ U).ι.base) := rfl
    rw [h1, Set.range_comp]
    simp only [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact Set.image_preimage_eq _ hsurj
  obtain ⟨φ, hfac⟩ : ∃ φ : (f ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      φ.hom ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ U).ι ≫ f) U.ι hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have heq : (f ⁻¹ᵁ U).ι ≫ f ≫ g = φ.hom ≫ U.ι ≫ g := by
    rw [← Category.assoc, ← hfac, Category.assoc]
  rw [heq]
  have := hU
  infer_instance

private theorem property_respects_equality_blowup_boundary_convergence {W' W : Scheme.{u}} {f f' : W' ⟶ W}
    (h : f = f') (hf : pointwise_open_immersion f') : pointwise_open_immersion f := by
  subst h
  exact hf

theorem property_preserved_by_diagram_component {X' X : Scheme.{u}} {g : X' ⟶ X}
    (hg : pointwise_open_immersion g) {t : blowup_sequence X'} {s : blowup_sequence X}
    (D : morphism_of_tower_data g t s) (i : ℕ) (hi : i ≤ t.length) :
    pointwise_open_immersion (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
    intro hi
    exact property_respects_equality_blowup_boundary_convergence D.tower_morphism_comp_zero_formula
      (pointwise_open_immersion.property_composed_with_iso_left t.isoZero.hom (g ≫ s.isoZero.inv)
        (pointwise_open_immersion.admissible_composed_with_iso g s.isoZero.inv hg))
  | succ n ih =>
    intro hi
    have hn : n < t.length := hi
    exact open_cover_pullback.open_immersion_of_pullback_left (D.pullback n hn) (ih hn.le)

theorem composition_preserves_property_blowup_boundary_convergence (T : torsion_data.{u}) (h : valid_induction_hypothesis P T)
    (d : scheme_tower T.scheme)
    (D : morphism_of_tower_data (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
      (construct_resolution_data hinv A T h.valid).to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i ≤ (construct_resolution_data hinv A T h.valid).length) :
    pointwise_open_immersion
      (D.comp i ((construct_resolution_data hinv A T h.valid).length_le_underlying hi)) :=
  property_preserved_by_diagram_component
    (open_cover_pullback.thickening_map_is_quasi_compact T h.valid) D i
    ((construct_resolution_data hinv A T h.valid).length_le_underlying hi)

theorem noetherian_divisor_components (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (d : scheme_tower X) (i : ℕ) (hi : i ≤ d.length) :
    AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have hi' : i ≤ d.to_sphereLike.length := by
    rw [scheme_tower.to_sphereLike_length]
    exact hi
  have h : AlgebraicGeometry.IsNoetherian (d.to_sphereLike.blowup_sequence_term i) :=
    filtration_term_noetherian d.to_sphereLike i hi'
  rwa [scheme_tower.to_sphereLike_obj] at h

theorem locally_noetherian_divisor_and_chain (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (T : torsion_data.{u})
    (h : valid_induction_hypothesis P T) (d : scheme_tower T.scheme)
    (_hd : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
      (construct_resolution_data hinv A T h.valid).to_sphereLike d.to_sphereLike) :
    (∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i)) ∧
      ∀ i ≤ (construct_resolution_data hinv A T h.valid).length,
        AlgebraicGeometry.IsLocallyNoetherian ((construct_resolution_data hinv A T h.valid).obj i) := by
  have := h.valid.locally_finite_type_13
  have := h.valid.quasi_compact_hyp
  have : IsNoetherianRing ↑(CommRingCat.of T.base) := inferInstanceAs (IsNoetherianRing T.base)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    noetherian_of_locally_finite_type T.stratum_inclusion
  have cone_satisfaction := atlas_tower_lift_construction.constructed_derivative_bound_satisfies_property T h.valid
    (h_nonzero_points_sum.ih_for_resolution T h.valid h.invariant_preservation_second)
  have hvc : (atlas_tower_lift_construction.atlas_chart_object T h.valid).good_hypotheses :=
    h_nonzero_points_sum.h_inductive_hypothesis T h.valid h.invariant_preservation_second cone_satisfaction
  have := hvc.locally_finite_type_13
  have := hvc.quasi_compact_hyp
  have : IsNoetherianRing ↑(CommRingCat.of (atlas_tower_lift_construction.atlas_chart_object T h.valid).base) :=
    inferInstanceAs (IsNoetherianRing (atlas_tower_lift_construction.atlas_chart_object T h.valid).base)
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (atlas_tower_lift_construction.atlas_chart_object T h.valid).base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian (atlas_tower_lift_construction.atlas_chart_object T h.valid).scheme :=
    noetherian_of_locally_finite_type (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion
  constructor
  · intro i hi
    have := noetherian_divisor_components T.scheme d i hi
    infer_instance
  · intro i hi
    have := noetherian_divisor_components (atlas_tower_lift_construction.atlas_chart_object T h.valid).scheme
      (construct_resolution_data hinv A T h.valid).toscheme_tower i hi
    infer_instance

theorem multiplicity_bound_on_components (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (T : torsion_data.{u})
    (frame_derivative_formula : T.good_hypotheses) (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.tower_data_type) (i : ℕ) (hi : i ≤ s.length) (x : ↥(s.blowup_sequence_term i)) :
    ideal_sheaf_order (s.ideal i) x ≤ (T.mult : ℕ∞) :=
  h_nonzero_points_sum.multiplicity_bound_chain T frame_derivative_formula add_order_eq_n s i hi x

private theorem ideal_sheaf_comap_iso_blowup_boundary_convergence {X Y : Scheme.{u}} (φ : X ≅ Y)
    (J : Y.IdealSheafData) :
    pushforward_ideal φ.inv J = J.comap φ.hom := by
  have h1 : (pushforward_ideal φ.inv J).comap φ.inv = J :=
    ideal_sheaf_data_map_comap_eq φ.inv J
  have h2 : ((pushforward_ideal φ.inv J).comap φ.inv).comap φ.hom = pushforward_ideal φ.inv J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc pushforward_ideal φ.inv J = ((pushforward_ideal φ.inv J).comap φ.inv).comap φ.hom := h2.symm
    _ = J.comap φ.hom := by rw [h1]

theorem closed_immersion_substitution_dim_preserved (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [AlgebraicGeometry.IsClosedImmersion e] (hq : e ≫ T.stratum_inclusion = q)
    (J : Y.IdealSheafData) (left_kernel_of_one_minus_eps : (T.subst Y q J []).good_hypotheses)
    (ε : Y ⟶ (Scheme.Hom.ker e).subscheme)
    (hε : ε ≫ (Scheme.Hom.ker e).subschemeι = e) :
    (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion) (pushforward_ideal ε J) []).good_hypotheses ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion) (pushforward_ideal ε J) []).dim
        = (T.subst Y q J []).dim := by
  have : CategoryTheory.Mono ((Scheme.Hom.ker e).subschemeι) := inferInstance
  have h_epsilon_eq_inv : ε = (closed_immersion_ker_isomorphic_to_source e).inv := by
    apply (CategoryTheory.cancel_mono ((Scheme.Hom.ker e).subschemeι)).mp
    rw [hε, closed_immersion_ker_iso_inverse_composed]
  subst h_epsilon_eq_inv
  have h_smooth_6 : AlgebraicGeometry.Smooth q := by
    have h := left_kernel_of_one_minus_eps.smooth
    rwa [torsion_data.subst_morphism_eq] at h
  have locally_finite_type_2 : AlgebraicGeometry.LocallyOfFiniteType q := by
    have h := left_kernel_of_one_minus_eps.locally_finite_type_13
    rwa [torsion_data.subst_morphism_eq] at h
  have quasi_compact_4 : AlgebraicGeometry.QuasiCompact q := by
    have h := left_kernel_of_one_minus_eps.quasi_compact_hyp
    rwa [torsion_data.subst_morphism_eq] at h
  have h_gen_generic_2 : gen_generic_preservation J := by
    have h := left_kernel_of_one_minus_eps.generic_preservation_2
    rwa [torsion_data.subst_ideal_eq] at h
  have v_le_bound_expr : (Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion
      = (closed_immersion_ker_isomorphic_to_source e).hom ≫ q := by
    rw [← hq, ← Category.assoc, closed_immersion_ker_iso_composed_with_f]
  have h_smooth_frac : AlgebraicGeometry.Smooth
      ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion) := by
    rw [v_le_bound_expr]
    infer_instance
  have h_intro_bound_4 : AlgebraicGeometry.LocallyOfFiniteType
      ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion) := by
    rw [v_le_bound_expr]
    infer_instance
  have homogeneous_scaling : AlgebraicGeometry.QuasiCompact
      ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion) := by
    rw [v_le_bound_expr]
    infer_instance
  have hnz : gen_generic_preservation (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) := by
    rw [ideal_sheaf_comap_iso_blowup_boundary_convergence (closed_immersion_ker_isomorphic_to_source e) J]
    exact ideal_sheaf_property_preserved_under_iso (closed_immersion_ker_isomorphic_to_source e) J h_gen_generic_2
  have hdim : scheme_dim ((Scheme.Hom.ker e).subscheme) = scheme_dim Y := by
    rw [scheme_dim_unfold, scheme_dim_unfold,
      homeomorphism_krull_dim_eq (Scheme.homeoOfIso (closed_immersion_ker_isomorphic_to_source e))]
  exact ⟨⟨frame_derivative_formula.charZero, h_intro_bound_4, hnz, frame_derivative_formula.one_le_mult, homogeneous_scaling, h_smooth_frac,
    smooth_global_condition ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)⟩, hdim⟩

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution

end

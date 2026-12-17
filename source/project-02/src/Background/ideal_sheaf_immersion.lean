import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.complement_support_schemes
import Background.ideal_sheaf_localization_4
import Background.coproduct_injection_topology
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.etale_ideal_sheaf_pushforward
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.scheme_cover_open_immersion
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution.ideal_sheaf_cover_components

private theorem bijective_ring_hom_preserves_ideal_infimum {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {ι : Type*} (K : ι → Ideal A) :
    Ideal.map φ (⨅ i, K i) = ⨅ i, Ideal.map φ (K i) :=
  (Ideal.relIsoOfBijective φ hφ).symm.map_iInf K

private theorem open_immersion_app_le_ring_hom_bijective {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (S : A.Opens) (e : S ≤ g ⁻¹ᵁ (g ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE g (g ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE g (g ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' g S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem ideal_sheaf_infimum_evaluates_pointwise {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (⨅ i, I i).ideal U = ⨅ i, (I i).ideal U := by
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_iInf, iInf_apply]

theorem comap_iInf_x {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hU : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) :=
    (f.preimage_image_eq (V : X.Opens)).ge
  have hbij : Function.Bijective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom :=
    open_immersion_app_le_ring_hom_bijective f (V : X.Opens) e
  have key : ∀ I : Y.IdealSheafData, (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := fun I =>
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I f ⟨f ''ᵁ (V : X.Opens), hU⟩ V e
  have h1 : (⨅ i, J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩
      = ⨅ i, (J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩ :=
    ideal_sheaf_infimum_evaluates_pointwise J ⟨f ''ᵁ (V : X.Opens), hU⟩
  have h2 : (⨅ i, (J i).comap f).ideal V = ⨅ i, ((J i).comap f).ideal V :=
    ideal_sheaf_infimum_evaluates_pointwise (fun i => (J i).comap f) V
  rw [h2, key (⨅ i, J i), h1, bijective_ring_hom_preserves_ideal_infimum _ hbij]
  exact iInf_congr fun i => (key (J i)).symm

theorem open_immersion_quasi_compact_ker_comap_identity {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  exact ideal_sheaf_smooth_resolution.ker_comap_subscheme_open_immersion I f

theorem disjoint_open_immersion_ker_comap_top {X X' Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : X' ⟶ Y) [QuasiCompact g]
    (hdisj : ∀ (x : ↥X) (x' : ↥X'), f.base x ≠ g.base x') (J : X'.IdealSheafData) :
    ((J.subschemeι ≫ g).ker).comap f = ⊤ := by
  refine ideal_sheaf_smooth_resolution.comap_top_of_disjoint_support f ((J.subschemeι ≫ g).ker) ?_
  intro x hx
  have hx' : f.base x ∈ (((J.subschemeι ≫ g).ker).support : Set ↥Y) := hx
  rw [Scheme.Hom.support_ker] at hx'
  have hopen : IsOpen (Set.range ⇑f.base) := f.isOpenEmbedding.isOpen_range
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hx' (Set.range ⇑f.base) hopen (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := hy1
  obtain ⟨w, hw⟩ := hy2
  have hwe : g.base (J.subschemeι.base w) = y := by
    rw [← hw]
    simp
  exact hdisj x₀ (J.subschemeι.base w) (hx₀.trans hwe.symm)

variable (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses)

instance closed_immersion_instance_for_cover_component (i : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx) :
    IsClosedImmersion (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) :=
  ideal_sheaf_smooth_resolution.sigma_inclusion_is_closed_immersion
    (fun j : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx => open_cover_pullback.cover_piece_scheme T frame_derivative_formula j) i

theorem closed_immersion_for_cover_component (i : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx) :
    IsClosedImmersion (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) :=
  closed_immersion_instance_for_cover_component T frame_derivative_formula i

theorem quasi_compact_for_cover_component (i : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx) :
    QuasiCompact (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) :=
  ideal_sheaf_smooth_resolution.sigma_inclusion_is_quasi_compact
    (fun j : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx => open_cover_pullback.cover_piece_scheme T frame_derivative_formula j) i

instance quasi_compact_instance_for_cover_component (i : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx) :
    QuasiCompact (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) :=
  quasi_compact_for_cover_component T frame_derivative_formula i

theorem cover_components_have_disjoint_images {i j : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx} (hij : i ≠ j)
    (x : ↥(open_cover_pullback.cover_piece_scheme T frame_derivative_formula i)) (y : ↥(open_cover_pullback.cover_piece_scheme T frame_derivative_formula j)) :
    (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i).base x ≠ (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula j).base y := by
  exact ideal_sheaf_smooth_resolution.sigma_injections_have_disjoint_range
    (fun k : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx => open_cover_pullback.cover_piece_scheme T frame_derivative_formula k) hij x y

theorem cover_component_ker_comap_recovers_ideal (i : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx) :
    ((((atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).span_of_evaluated_polys i).subschemeι ≫
        open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i).ker).comap (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) =
      (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).span_of_evaluated_polys i := by
  exact open_immersion_quasi_compact_ker_comap_identity (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) _

theorem cross_component_ker_comap_is_top {i j : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx} (hij : i ≠ j) :
    ((((atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).span_of_evaluated_polys j).subschemeι ≫
        open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula j).ker).comap (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) = ⊤ := by
  exact disjoint_open_immersion_ker_comap_top (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula j)
    (cover_components_have_disjoint_images T frame_derivative_formula hij) _

theorem global_ideal_comap_cover_component (i : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx) :
    (atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula).comap (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) =
      (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).span_of_evaluated_polys i := by
  have key : (⨅ j : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx,
      (((atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).span_of_evaluated_polys j).subschemeι ≫
        open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula j).ker).comap (open_cover_pullback.cover_inclusion_morphism T frame_derivative_formula i) =
      (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).span_of_evaluated_polys i := by
    rw [comap_iInf_x]
    refine le_antisymm (le_trans (iInf_le _ i) (le_of_eq (cover_component_ker_comap_recovers_ideal T frame_derivative_formula i)))
      (le_iInf fun j => ?_)
    rcases eq_or_ne j i with rfl | h
    · exact le_of_eq (cover_component_ker_comap_recovers_ideal T frame_derivative_formula _).symm
    · rw [cross_component_ker_comap_is_top T frame_derivative_formula h.symm]
      exact le_top
  exact key

theorem ideal_sheaf_comap_inverse_image_identity (i : (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).idx) :
    ideal_sheaf_data_restrict (X := (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).scheme)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula) (open_cover_pullback.cover_piece_opens_range T frame_derivative_formula i) =
      ((atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula).span_of_evaluated_polys i).comap (open_cover_pullback.cover_piece_iso T frame_derivative_formula i).inv := by
  rw [open_cover_pullback.ideal_sheaf_comap_chart T frame_derivative_formula i (atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula)]
  exact congrArg
    (fun J : (open_cover_pullback.cover_piece_scheme T frame_derivative_formula i).IdealSheafData =>
      J.comap (open_cover_pullback.cover_piece_iso T frame_derivative_formula i).inv)
    (global_ideal_comap_cover_component T frame_derivative_formula i)

theorem locally_of_finite_type_ideal_sheaf_property
    [AlgebraicGeometry.LocallyOfFiniteType (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion]
    (cone_satisfaction : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula) frame_derivative_formula.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula) (atlas_tower_lift_construction.multiplicity_index T)) :
    ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).base
      (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).ideal
      (atlas_tower_lift_construction.multiplicity_index T) (atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula) :=
  ideal_sheaf_smooth_resolution.regularity_from_valid_data T frame_derivative_formula cone_satisfaction (global_ideal_comap_cover_component T frame_derivative_formula)

theorem smooth_base_change_smoothness_pointwise
    (cone_satisfaction : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula) frame_derivative_formula.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula) (atlas_tower_lift_construction.multiplicity_index T))
    (x : ↥(atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).scheme) :
    locally_split_by_chart (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula] x :=
  ideal_sheaf_smooth_resolution.atlas_ideal_sheaf_pointwise T frame_derivative_formula cone_satisfaction (global_ideal_comap_cover_component T frame_derivative_formula) x

theorem smooth_base_change_smoothness_global
    (cone_satisfaction : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula) frame_derivative_formula.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula) (atlas_tower_lift_construction.multiplicity_index T))
    (aeval_homogeneous_scaling_span_integrality_transcendence : ideal_sheaf_smooth_over_field (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula)) :
    tale_covering_condition (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula] :=
  ideal_sheaf_smooth_resolution.membership_from_valid_data T frame_derivative_formula cone_satisfaction (global_ideal_comap_cover_component T frame_derivative_formula) aeval_homogeneous_scaling_span_integrality_transcendence

end ideal_sheaf_smooth_resolution.ideal_sheaf_cover_components

end

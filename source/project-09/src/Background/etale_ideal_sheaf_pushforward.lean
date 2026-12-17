import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.variable_ideal_rees_algebra
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_jacobian_2
import Background.scheme_open_cover_reduced
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.surjectivity_divisor_map
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.scheme_cover_open_immersion
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem morphism_restrict_compatibility {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) {U : Y.Opens} {n : ℕ}
    (c : tale_chart_data q U n) :
    (morphismRestrict g U ≫ c.map) ≫ affine_space_structure_morphism k n =
      AlgebraicGeometry.Scheme.Opens.ι ((TopologicalSpace.Opens.map g.base).obj U) ≫ (g ≫ q) := by
  rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, morphismRestrict_ι, Category.assoc]

private theorem morphism_restrict_etale {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : tale_chart_data q U n) :
    AlgebraicGeometry.Etale (morphismRestrict g U ≫ c.map) := by
  have := c.etale_map
  infer_instance

def tale_chart_data.pullback_chart_data_ideal_sheaf_smooth_resolution {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : tale_chart_data q U n) :
    tale_chart_data (g ≫ q) ((TopologicalSpace.Opens.map g.base).obj U) n where
  map := morphismRestrict g U ≫ c.map
  tale_chart_commute := morphism_restrict_compatibility g c
  etale_map := morphism_restrict_etale g c

@[simp] theorem tale_chart_data.pullback_chart_data_map_simp {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : tale_chart_data q U n) :
    (tale_chart_data.pullback_chart_data_ideal_sheaf_smooth_resolution g c).map = morphismRestrict g U ≫ c.map := rfl

def ideal_sheaf_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  sSup {J : Y.IdealSheafData | J.comap f ≤ I}

private theorem ideal_sheaf_pushforward_alt {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    ideal_sheaf_pushforward f I = pushforward_ideal f I :=
  le_antisymm (sSup_le fun _ left_kernel_of_one_minus_eps => Scheme.IdealSheafData.le_map_iff_comap_le.mpr left_kernel_of_one_minus_eps)
    (le_sSup (Scheme.IdealSheafData.comap_map_le I f))

theorem ideal_sheaf_decomposition_as_infimum (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses) :
    atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight =
      ⨅ i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx,
        ideal_sheaf_pushforward (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i) ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i) := by
  have h : ∀ i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx,
      pushforward_ideal ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).ι i)
          ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i) =
        ideal_sheaf_pushforward (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i)
          ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i) :=
    fun _ => (ideal_sheaf_pushforward_alt _ _).symm
  show (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).divisor_ideal_sheaf_data = _
  unfold divisor_cover_construction.finite_open_cover_data.divisor_ideal_sheaf_data
  exact iInf_congr h

theorem ideal_sheaf_le_pushforward_component (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx) :
    atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight ≤
      ideal_sheaf_pushforward (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i) ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i) := by
  refine le_trans (le_of_eq (ideal_sheaf_decomposition_as_infimum T boolean_component_weight)) ?_
  exact iInf_le (fun j : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx =>
    ideal_sheaf_pushforward (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight j) ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys j)) i

theorem ideal_sheaf_comap_le_component (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx) :
    (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight).comap (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i) ≤
      (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i :=
  le_trans (Scheme.IdealSheafData.comap_mono _
      ((ideal_sheaf_le_pushforward_component T boolean_component_weight i).trans_eq (ideal_sheaf_pushforward_alt _ _)))
    (Scheme.IdealSheafData.comap_map_le _ _)

private theorem open_range_subset_carrier {X : Scheme.{u}} (U : X.Opens) :
    Set.range U.ι.base ⊆ (U : Set ↥X) :=
  (Scheme.Opens.range_ι U).subset

private theorem ideal_sheaf_comap_commutes {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Z) (a' : W ⟶ Y)
    (b' : Y ⟶ Z) (hsq : a ≫ b = a' ≫ b') (I : Z.IdealSheafData) :
    (I.comap b).comap a = (I.comap b').comap a' := by
  have h1 : (I.comap b).comap a = I.comap (a ≫ b) := by
    simp [Scheme.IdealSheafData.comap_comp]
  have h2 : (I.comap b').comap a' = I.comap (a' ≫ b') := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [h1, h2, hsq]

private theorem atlas_transition_comap_identity (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (hres : ∀ i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx,
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight).comap (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i) =
        (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i)
    (i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx) :
    @ideal_sheaf_data_restrict (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).scheme
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight) (open_cover_pullback.cover_piece_opens_range T boolean_component_weight i) =
      ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i).comap (open_cover_pullback.cover_piece_iso T boolean_component_weight i).inv :=
  (open_cover_pullback.ideal_sheaf_comap_chart T boolean_component_weight i (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight)).trans
    (congrArg (fun J : (open_cover_pullback.cover_piece_scheme T boolean_component_weight i).IdealSheafData =>
      J.comap (open_cover_pullback.cover_piece_iso T boolean_component_weight i).inv) (hres i))

theorem regularity_from_valid_data (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    [AlgebraicGeometry.LocallyOfFiniteType (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion]
    (cone_satisfaction : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight) boolean_component_weight.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight) (atlas_tower_lift_construction.multiplicity_index T))
    (hres : ∀ i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx,
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight).comap (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i) =
        (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i) :
    ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).base
      (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).ideal
      (atlas_tower_lift_construction.multiplicity_index T) (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight) := by
  have := boolean_component_weight.charZero
  have := boolean_component_weight.smooth
  have := boolean_component_weight.locally_finite_type_13
  have h_locally_finite_type_16 : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight ≫ T.stratum_inclusion) :=
    (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion)
  intro x
  obtain ⟨i, hxi⟩ := open_cover_pullback.cover_covers_total_space T boolean_component_weight x
  have h_is_affine_6 : AlgebraicGeometry.IsAffine (open_cover_pullback.cover_piece_scheme T boolean_component_weight i) := cone_satisfaction.is_affine_open_3 i
  have h_affine_open_6 : IsAffineOpen (open_cover_pullback.cover_piece_opens_range T boolean_component_weight i) :=
    isAffineOpen_opensRange (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i)
  refine ⟨open_cover_pullback.cover_piece_opens_range T boolean_component_weight i, h_affine_open_6, hxi, ?_⟩
  have h_cover_inclusion_eq : open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i ≫ atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight =
      ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).open_cover_sets i).ι :=
    sigma_composes_with_union_morphism T.scheme (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).open_cover_sets i
  have hsub : ∀ y : ↥(atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).scheme,
      y ∈ (↑(open_cover_pullback.cover_piece_opens_range T boolean_component_weight i) :
        Set ↥(atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).scheme) →
      (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight).base y ∈
        (↑((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).open_cover_sets i) : Set ↥T.scheme) := by
    intro y hy
    have hy' : y ∈ Set.range (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i).base := hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight).base ((open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i).base z) =
        ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).open_cover_sets i).ι.base z := by
      rw [← h_cover_inclusion_eq]
      rfl
    rw [hz]
    exact open_range_subset_carrier _ ⟨z, rfl⟩
  rcases cone_satisfaction.dichotomy i with ⟨hdisj, htop⟩ | ⟨n, c, j, hloc, unitary_inverse_product⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy2
      have h_recursion_snd : y ∈ ideal_sheaf_vanishing_set
          ((atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight).comap (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight))
          (atlas_tower_lift_construction.multiplicity_index T) := hy
      rw [smooth_comap_ideal_sheaf_sing_locus_pullback T.base T.stratum_inclusion (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight)
        (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight) (atlas_tower_lift_construction.multiplicity_index T)] at h_recursion_snd
      have h_y_in_ball : (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight).base y ∈
          ideal_sheaf_vanishing_set (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight) (atlas_tower_lift_construction.multiplicity_index T) := h_recursion_snd
      exact (Set.disjoint_left.mp hdisj) h_y_in_ball (hsub y hy2)
    · rw [atlas_transition_comap_identity T boolean_component_weight hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
  · right
    refine ⟨n, open_cover_pullback.section_pullback T boolean_component_weight i c, j, ?_, ?_⟩
    · rw [atlas_transition_comap_identity T boolean_component_weight hres i, hloc]
      exact (open_cover_pullback.section_pullback_eval T boolean_component_weight i c {j}).symm
    · have monic_map_eq : c.pullback_ideal {j} ≤
          (iterate_ideal_sheaf_op T.base T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight)
            (atlas_tower_lift_construction.multiplicity_index T)).comap
            ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).open_cover_sets i).ι := unitary_inverse_product
      have hmax : iterate_ideal_sheaf_op (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).base
            (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion
            (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).ideal (atlas_tower_lift_construction.multiplicity_index T) =
          (iterate_ideal_sheaf_op T.base T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight)
            (atlas_tower_lift_construction.multiplicity_index T)).comap (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight) :=
        smooth_rank_stratification_comap T.base T.stratum_inclusion (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight)
          (atlas_tower_lift_construction.multiplicity_index T - 1) (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight)
      have h1 : (open_cover_pullback.section_pullback T boolean_component_weight i c).pullback_ideal {j}
          = (c.pullback_ideal {j}).comap (open_cover_pullback.cover_piece_iso T boolean_component_weight i).inv :=
        open_cover_pullback.section_pullback_eval T boolean_component_weight i c {j}
      have h2 := ideal_sheaf_comap_commutes (open_cover_pullback.cover_piece_opens_range T boolean_component_weight i).ι
        (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight)
        (open_cover_pullback.cover_piece_iso T boolean_component_weight i).inv ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).open_cover_sets i).ι
        (open_cover_pullback.eta_comp_eq_inv_comp_eta T boolean_component_weight i)
        (iterate_ideal_sheaf_op T.base T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight)
          (atlas_tower_lift_construction.multiplicity_index T))
      have h3 : (c.pullback_ideal {j}).comap (open_cover_pullback.cover_piece_iso T boolean_component_weight i).inv ≤
          ((iterate_ideal_sheaf_op T.base T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight)
            (atlas_tower_lift_construction.multiplicity_index T)).comap
              ((atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).open_cover_sets i).ι).comap
            (open_cover_pullback.cover_piece_iso T boolean_component_weight i).inv :=
        Scheme.IdealSheafData.comap_mono _ monic_map_eq
      show (open_cover_pullback.section_pullback T boolean_component_weight i c).pullback_ideal {j} ≤
        ideal_sheaf_data_restrict (iterate_ideal_sheaf_op (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).base
          (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion
          (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).ideal (atlas_tower_lift_construction.multiplicity_index T))
          (open_cover_pullback.cover_piece_opens_range T boolean_component_weight i)
      rw [hmax]
      exact (le_of_eq h1).trans (le_of_le_of_eq h3 h2.symm)

theorem atlas_ideal_sheaf_pointwise (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (cone_satisfaction : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight) boolean_component_weight.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight) (atlas_tower_lift_construction.multiplicity_index T))
    (hres : ∀ i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx,
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight).comap (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i) =
        (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i)
    (x : ↥(atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).scheme) :
    locally_split_by_chart (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight] x := by
  obtain ⟨i, hxi⟩ := open_cover_pullback.cover_covers_total_space T boolean_component_weight x
  have h1 := open_cover_pullback.ideal_sheaf_comap_chart T boolean_component_weight i (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight)
  rcases cone_satisfaction.dichotomy i with ⟨h_dichotomy_case, htop⟩ | ⟨n, c, j, hlocal, h_local_bound_2⟩
  · have h2 : ((atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight).comap (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i)).comap
        (open_cover_pullback.cover_piece_iso T boolean_component_weight i).inv = ⊤ := by
      rw [hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
    have key := h1.trans h2
    have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion := by
      have := atlas_tower_lift_construction.atlas_transition_smooth T boolean_component_weight
      have := boolean_component_weight.smooth
      exact (inferInstance : AlgebraicGeometry.Smooth
        (atlas_tower_lift_construction.atlas_transition_morphism T boolean_component_weight ≫ T.stratum_inclusion))
    obtain ⟨U, m, hxU, hUle, -, ⟨ch⟩⟩ :=
      smooth_point_has_local_etale_chart_in_given_open (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion x
        (open_cover_pullback.cover_piece_opens_range T boolean_component_weight i) hxi
    have ideal_sheaf_trivial : ideal_sheaf_data_restrict (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight) U = ⊤ := by
      apply section_top_restriction_top <;> assumption
    refine intro_2 ⟨U, hxU, m, ch, fun _ => none, ?_, ?_, ?_⟩
    · intro r _hr s _hs t monic_root_height_bound _hst
      simp at monic_root_height_bound
    · intro r hr h_witness_38
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact ideal_sheaf_trivial
    · intro r _hr t monic_root_height_bound
      simp at monic_root_height_bound
  · have h2 : ((atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight).comap (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i)).comap
        (open_cover_pullback.cover_piece_iso T boolean_component_weight i).inv = (open_cover_pullback.section_pullback T boolean_component_weight i c).pullback_ideal {j} := by
      rw [hres i, hlocal, open_cover_pullback.section_pullback_eval]
    have key := h1.trans h2
    refine intro_2
      ⟨open_cover_pullback.cover_piece_opens_range T boolean_component_weight i, hxi, n, open_cover_pullback.section_pullback T boolean_component_weight i c, fun _ => some j,
        ?_, ?_, ?_⟩
    · intro r hr s hs t h_triangle_ineq_2 _hst
      have hr1 : r < 1 := by simpa using hr
      have hs1 : s < 1 := by simpa using hs
      omega
    · intro r _hr hnone
      simp at hnone
    · intro r hr t monic_root_height_bound
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      obtain rfl : j = t := Option.some.inj monic_root_height_bound
      exact key

theorem membership_from_valid_data (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (cone_satisfaction : divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight) boolean_component_weight.locally_finite_type_13
      (atlas_tower_lift_construction.ideal_sup_weighted_product T boolean_component_weight) (atlas_tower_lift_construction.multiplicity_index T))
    (hres : ∀ i : (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).idx,
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight).comap (open_cover_pullback.cover_inclusion_morphism T boolean_component_weight i) =
        (atlas_tower_lift_construction.construct_derivative_bound T boolean_component_weight).span_of_evaluated_polys i)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ideal_sheaf_smooth_over_field (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight)) :
    tale_covering_condition (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight] := by
  refine (tale_covering_condition_iff _ _).mpr
    ⟨?_, fun x => atlas_ideal_sheaf_pointwise T boolean_component_weight cone_satisfaction hres x⟩
  intro D hD
  have hD' : D = atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight := List.mem_singleton.mp hD
  subst hD'
  exact aeval_homogeneous_scaling_span_integrality_transcendence

end ideal_sheaf_smooth_resolution

end

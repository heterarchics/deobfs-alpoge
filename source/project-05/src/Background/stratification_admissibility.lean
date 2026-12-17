import Mathlib
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.smooth_base_change_finite_type
import Background.irreducible_topology_properties
import Background.ideal_sheaf_valuation
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_conditions_2
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.torsion_data_construction
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace open_immersion_smooth_transfer

abbrev embed_ideal_data (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) :
    tower_resolution_data D.ambient_structure_morphism (AlgebraicGeometry.Scheme.Hom.ker D.emb) [] :=
  A k D.ambient_affine_space D.ambient_structure_morphism (AlgebraicGeometry.Scheme.Hom.ker D.emb)
    D.gen_preservation_2 [] D.tale_covering_cond

theorem embed_result_tower_eq (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) :
    (D.extend_data_with_ambient A).chain_from_embedding = (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).toblowup_sequence :=
  D.convert_field_preserved A

structure stratification_admissibility_conditions (V : ideal_sheaf_data_for_all_schemes.{u}) (A : smooth_ideal_sheaf_data_family.{u}) : Prop where
  stage_scheme_is_noetherian : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ),
      i ≤ (D.extend_data_with_ambient A).edge_length →
        TopologicalSpace.NoetherianSpace ↥((D.extend_data_with_ambient A).tower_subscheme i)
  base_map_is_closed_embedding : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ),
      i ≤ (D.extend_data_with_ambient A).edge_length →
        Topology.IsClosedEmbedding ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base
  admissibility : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ),
      i ≤ (D.extend_data_with_ambient A).edge_length →
      ∀ C ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme i),
      ∀ ξ : ↥((D.extend_data_with_ambient A).tower_subscheme i), IsGenericPoint ξ C →
      ∀ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).boundary i,
        ((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base ξ ∉
          (E.support : Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i))
  stratification_admissibility : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ),
      i ≤ (D.extend_data_with_ambient A).edge_length →
      ∀ C ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme i),
      ∀ ξ : ↥((D.extend_data_with_ambient A).tower_subscheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C),
        ideal_sheaf_agree_at_point ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
            (V ((D.extend_data_with_ambient A).step_three i)
              ⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C, hC⟩)
            (((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base ξ) ∧
          ideal_sheaf_order ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
            (((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base ξ) = 1

theorem disjoint_strata_from_ideal_conditions
    {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i)]
    (I : (S.step_three i).IdealSheafData) (Mem : Set ↥(S.step_three i))
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.tower_subscheme i),
      ∀ ξ : ↥(S.tower_subscheme i), IsGenericPoint ξ C → ((S.tower_subscheme_inclusion i).base ξ) ∉ Mem)
    (h_log_height_bound_11 : ∀ C ∈ irreducibleComponents ↥(S.tower_subscheme i),
      ∀ ξ : ↥(S.tower_subscheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.tower_subscheme_inclusion i).base '' C),
        ideal_sheaf_agree_at_point I (V (S.step_three i) ⟨⇑(S.tower_subscheme_inclusion i).base '' C, hC⟩) ((S.tower_subscheme_inclusion i).base ξ) ∧
          ideal_sheaf_order I ((S.tower_subscheme_inclusion i).base ξ) = 1)
    (h_analytic_at_6 : ∃ q : S.step_three i ⟶ Spec (CommRingCat.of k),
      ideal_sheaf_relation (S.step_three i) q I 1 Mem (S.center_ideal_data i))
    {C₁ C₂ : Set ↥(S.tower_subscheme i)}
    (h₁ : C₁ ∈ S.good_irreducible_components_nash_blowing_up_tower i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.tower_subscheme i))
    (h₂' : C₂ ∉ S.good_irreducible_components_nash_blowing_up_tower i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := h_analytic_at_6
  have hiso := implies_open_immersion_smooth_transfer_2 (V := V) hV hq
  have h_irred := ((S.good_irreducible_components_iff_nash_blowing_up_tower i C₁).1 h₁).1
  have h_good_irred_component := ((S.good_irreducible_components_iff_nash_blowing_up_tower i C₁).1 h₁).2
  have h_psi1_prop : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ h_irred
  have h_psi2_exists : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, h_sober_point_2⟩ := QuasiSober.sober h_irred.1 h_psi1_prop
  obtain ⟨ξ₂, term_uzishm⟩ := QuasiSober.sober h₂.1 h_psi2_exists
  have h_im_ge_one : IsClosed (⇑(S.tower_subscheme_inclusion i).base '' C₁) := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isClosedMap _ h_psi1_prop
  have h_is_closed_5 : IsClosed (⇑(S.tower_subscheme_inclusion i).base '' C₂) := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isClosedMap _ h_psi2_exists
  have h_irreducible_image_3 : IsIrreducible (⇑(S.tower_subscheme_inclusion i).base '' C₁) :=
    h_irred.1.image _ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.continuous.continuousOn
  have h_irreducible_image_2 : IsIrreducible (⇑(S.tower_subscheme_inclusion i).base '' C₂) :=
    h₂.1.image _ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.tower_subscheme_inclusion i).base ξ₁) (⇑(S.tower_subscheme_inclusion i).base '' C₁) :=
    isClosedEmbedding_generic_point_image nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_sober_point_2
  have hg2 : IsGenericPoint ((S.tower_subscheme_inclusion i).base ξ₂) (⇑(S.tower_subscheme_inclusion i).base '' C₂) :=
    isClosedEmbedding_generic_point_image nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat term_uzishm
  obtain ⟨exists_pair, obtain_result_2⟩ := h_log_height_bound_11 C₁ h_irred ξ₁ h_sober_point_2 h_im_ge_one
  obtain ⟨tower_bound_inequality, second_component_2⟩ := h_log_height_bound_11 C₂ h₂ ξ₂ term_uzishm h_is_closed_5
  have aux_claim_2 :
      ((S.tower_subscheme_inclusion i).base ξ₂) ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
    intro pair_in_set
    apply h₂'
    rw [S.good_irreducible_components_iff_nash_blowing_up_tower i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.step_three i) (S.center_ideal_data i))).mp pair_in_set⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.tower_subscheme_inclusion i).base '' C₁, ⇑(S.tower_subscheme_inclusion i).base '' C₂,
      (S.tower_subscheme_inclusion i).base ξ₁, (S.tower_subscheme_inclusion i).base ξ₂, (S.tower_subscheme_inclusion i).base x,
      h_im_ge_one, h_is_closed_5, h_irreducible_image_3, h_irreducible_image_2, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl h_good_irred_component aux_claim_2 (hmem C₁ h_irred ξ₁ h_sober_point_2) (hmem C₂ h₂ ξ₂ term_uzishm) exists_pair obtain_result_2
    ((multiplicity_pos_iff_support I ((S.tower_subscheme_inclusion i).base ξ₂)).1 (le_of_eq second_component_2.symm))

theorem stratum_is_open
    {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i)]
    (I : (S.step_three i).IdealSheafData) (Mem : Set ↥(S.step_three i))
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.tower_subscheme i),
      ∀ ξ : ↥(S.tower_subscheme i), IsGenericPoint ξ C → ((S.tower_subscheme_inclusion i).base ξ) ∉ Mem)
    (h_log_height_bound_11 : ∀ C ∈ irreducibleComponents ↥(S.tower_subscheme i),
      ∀ ξ : ↥(S.tower_subscheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.tower_subscheme_inclusion i).base '' C),
        ideal_sheaf_agree_at_point I (V (S.step_three i) ⟨⇑(S.tower_subscheme_inclusion i).base '' C, hC⟩) ((S.tower_subscheme_inclusion i).base ξ) ∧
          ideal_sheaf_order I ((S.tower_subscheme_inclusion i).base ξ) = 1)
    (h_analytic_at_6 : ∃ q : S.step_three i ⟶ Spec (CommRingCat.of k),
      ideal_sheaf_relation (S.step_three i) q I 1 Mem (S.center_ideal_data i)) :
    IsOpen (S.union_of_family i) := by
  rw [nash_blowing_up_data.union_of_family_eq]
  exact noetherian_union_open_if_disjoint_from_components _
    (fun C₁ hC₁ C₂ hC₂ h_lambda =>
      disjoint_strata_from_ideal_conditions hV S i I Mem nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hmem h_log_height_bound_11 h_analytic_at_6 hC₁ hC₂ h_lambda)

theorem disjoint_strata_applied
    {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    (hind : stratification_admissibility_conditions V (extract_resolution_object hres delta_bound_hypothesis))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ)
    (hi : i < (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length)
    {C₁ C₂ : Set ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme i)}
    (h₁ : C₁ ∈ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).good_irreducible_components_nash_blowing_up_tower i)
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme i))
    (h₂' : C₂ ∉ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).good_irreducible_components_nash_blowing_up_tower i) :
    Disjoint C₁ C₂ := by
  have := hind.stage_scheme_is_noetherian k Y indexed_family_pullback_along_sigma D i (le_of_lt hi)
  have hspec := (borel_x.lower_map_retraction_pair (build_resolution_data hres) hB
      (scheme_dim D.ambient_affine_space)).cert
      (make_triple_mult_one k D.ambient_affine_space D.ambient_structure_morphism (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (make_triple_mult_one_noetherian k D.ambient_affine_space D.ambient_structure_morphism
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.gen_preservation_2 [] D.tale_covering_cond)
      (le_of_eq (make_triple_mult_one_dim_eq k D.ambient_affine_space D.ambient_structure_morphism
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      i hi
  refine disjoint_strata_from_ideal_conditions hV
    (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)) i
    ((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).ideal i)
    (⋃ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).boundary i,
      (E.support : Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D (extract_resolution_object hres delta_bound_hypothesis)).blowup_sequence_term i)))
    (hind.base_map_is_closed_embedding k Y indexed_family_pullback_along_sigma D i (le_of_lt hi)) ?_ ?_ ⟨_, hspec⟩ h₁ h₂ h₂'
  · intro C hC ξ hξ hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact hind.admissibility k Y indexed_family_pullback_along_sigma D i (le_of_lt hi) C hC ξ hξ E hE hxE
  · exact hind.stratification_admissibility k Y indexed_family_pullback_along_sigma D i (le_of_lt hi)

theorem stratification_property_holds
    {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    (hind : stratification_admissibility_conditions V (extract_resolution_object hres delta_bound_hypothesis))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) :
    nash_blowing_up_data.covers_by_opens (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)) := by
  intro i hi
  have := hind.stage_scheme_is_noetherian k Y indexed_family_pullback_along_sigma D i (le_of_lt hi)
  rw [nash_blowing_up_data.union_of_family_eq]
  exact noetherian_union_open_if_disjoint_from_components _
    (fun C₁ hC₁ C₂ hC₂ h_lambda =>
      disjoint_strata_applied hV hres hB delta_bound_hypothesis hind k Y indexed_family_pullback_along_sigma D i hi hC₁ hC₂ h_lambda)

theorem main_conclusion_from_admissibility
    {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    (hind : stratification_admissibility_conditions V (extract_resolution_object hres delta_bound_hypothesis)) :
    has_open_cover_property (extract_resolution_object hres delta_bound_hypothesis) := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _ D
  exact stratification_property_holds hV hres hB delta_bound_hypothesis hind k Y indexed_family_pullback_along_sigma D

end open_immersion_smooth_transfer

end ideal_sheaf_smooth_resolution

end

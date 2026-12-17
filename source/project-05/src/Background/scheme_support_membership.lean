import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.smooth_invariant_properties
import Background.ideal_sheaf_pullback
import Background.nash_blowing_up_generic
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.divisor_cover_construction
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.center_subscheme_telescope
import Background.ideal_sheaf_support_6
import Background.noetherian_scheme_filtration
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.noetherian_scheme_immersion
import Background.tower_morphism_composition
import Background.generic_point_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem scheme_comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem open_immersion_stalk_map_is_iso {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f] (x : ↥A) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  infer_instance

namespace affine_embedding_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)

private theorem kernel_support_image_membership {W Z : Scheme.{u}} (g : W ⟶ Z) (q : ↥W) :
    g.base q ∈ ((AlgebraicGeometry.Scheme.Hom.ker g).support : Set ↥Z) := by
  have hle : AlgebraicGeometry.Scheme.Hom.ker
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι ≤
      AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _)
  have hfac : AlgebraicGeometry.IsClosedImmersion.lift
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle ≫
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι = g :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact ⟨(AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle).base q, by
    rw [← scheme_comp_base_apply, hfac]⟩

theorem support_membership_transfer (i : ℕ) (p : ↥(S.tower_subscheme i))
    (hp : p ∈ ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)))
    (hmem : (S.tower_subscheme_inclusion i).base p ∈ ((S.center_ideal_data i).support : Set ↥(S.step_three i))) :
    p ∈ (((S.kernel_ideal_sheaf i).support : TopologicalSpace.Closeds ↥(S.tower_subscheme i)) :
      Set ↥(S.tower_subscheme i)) := by
  have hU : p ∈ S.complement_open_set i := hp
  have htrace : p ∈ ((S.ideal_sheaf_comap i).support : Set ↥(S.tower_subscheme i)) := by
    rw [S.comap_ideal_sheaf_data_eq i]
    exact Scheme.IdealSheafData.comap_support_iff.mpr hmem
  have zero_character_bounded_denominator : (⟨p, hU⟩ : ↥(S.complement_open_set i)) ∈
      ((((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).support :
        TopologicalSpace.Closeds ↥(S.complement_open_set i).toScheme) :
        Set ↥(S.complement_open_set i).toScheme) :=
    Scheme.IdealSheafData.comap_support_iff.mpr htrace
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at zero_character_bounded_denominator
  obtain ⟨q, hq⟩ := zero_character_bounded_denominator
  have log_bound_2 := kernel_support_image_membership
    (((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι ≫ (S.complement_open_set i).ι) q
  rw [scheme_comp_base_apply, hq] at log_bound_2
  rw [S.kernel_ideal_sheaf_eq i]
  exact log_bound_2

private theorem base_image_in_closed_set
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (hopen : ∀ j < S.edge_length, IsOpen (S.union_of_family j))
    (commute_bound : S.support_image_in_closed_set) :
    ∀ (i : ℕ), i ≤ S.edge_length → ∀ p : ↥(S.tower_subscheme i),
      ¬ S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower i ((S.tower_subscheme_inclusion i).base p) →
      (S.telescope_to_zero i ≫ S.initial_map_to_Y).base p ∈
        ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have log_abs_ideal_bound : ∀ m, m ≤ S.edge_length → TopologicalSpace.NoetherianSpace ↥(S.step_three m) := by
    intro m hm
    have := hN m hm
    infer_instance
  intro i
  induction i with
  | zero =>
      intro _ p hp
      exact absurd (S.extend_data_with_ambient.base_point_in_set_zero _) hp
  | succ j ih =>
      intro hj p hp
      have h_j_lt_w : j < S.edge_length := Nat.lt_of_succ_le hj
      have h_degree_bound_3 : j ≤ S.edge_length := Nat.le_of_lt h_j_lt_w
      have hnj : TopologicalSpace.NoetherianSpace ↥(S.step_three j) := log_abs_ideal_bound j h_degree_bound_3
      have norm_eq_a : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme j) :=
        S.center_subscheme_noetherian j
      have noetherian_threshold_2 : TopologicalSpace.NoetherianSpace ↥(S.step_three (j + 1)) := log_abs_ideal_bound (j + 1) hj
      have key : (S.tower_subscheme_inclusion j).base ((S.subscheme_lift j).base p)
          = (S.tower_map_nash_blowing_up_tower j).base ((S.tower_subscheme_inclusion (j + 1)).base p) := by
        have h : (S.subscheme_lift j ≫ S.tower_subscheme_inclusion j).base p
            = (S.tower_subscheme_inclusion (j + 1) ≫ S.tower_map_nash_blowing_up_tower j).base p := by
          rw [S.subscheme_lift_commutes j]
        simpa using h
      have h_equiv : (S.telescope_to_zero (j + 1) ≫ S.initial_map_to_Y).base p
          = (S.telescope_to_zero j ≫ S.initial_map_to_Y).base ((S.subscheme_lift j).base p) := by
        simp
      rw [h_equiv]
      by_cases hc : (S.tower_map_nash_blowing_up_tower j).base ((S.tower_subscheme_inclusion (j + 1)).base p) ∈
          ((S.center_ideal_data j).support : Set ↥(S.step_three j))
      · have hfc : (S.subscheme_lift j).base p ∈
            ((S.complement_open_set j : (S.tower_subscheme j).Opens) : Set ↥(S.tower_subscheme j)) :=
          S.range_subset_of_opens j h_j_lt_w norm_eq_a noetherian_threshold_2 (hopen j h_j_lt_w) ⟨p, rfl⟩
        have hmem : (S.tower_subscheme_inclusion j).base ((S.subscheme_lift j).base p) ∈
            ((S.center_ideal_data j).support : Set ↥(S.step_three j)) := by
          rw [key]
          exact hc
        exact commute_bound j h_j_lt_w ((S.subscheme_lift j).base p)
          (S.support_membership_transfer j ((S.subscheme_lift j).base p)
            hfc hmem)
      · refine ih h_degree_bound_3 ((S.subscheme_lift j).base p) ?_
        intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
        have h_psi_prop_2 : S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower j ((S.tower_map_nash_blowing_up_tower j).base ((S.tower_subscheme_inclusion (j + 1)).base p)) := by
          rw [← key]
          exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
        exact hp ((S.extend_data_with_ambient.membership_succ_iff j ((S.tower_subscheme_inclusion (j + 1)).base p)).mpr ⟨hc, h_psi_prop_2⟩)

theorem base_image_in_closed_set_reduced [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (hopen : ∀ j < S.edge_length, IsOpen (S.union_of_family j))
    (commute_bound : S.support_image_in_closed_set)
    (i : ℕ) (hi : i ≤ S.edge_length) (p : ↥(S.tower_subscheme i))
    (hp : ¬ S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower i ((S.tower_subscheme_inclusion i).base p)) :
    (S.telescope_to_zero i ≫ S.initial_map_to_Y).base p ∈
      ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y) :=
  base_image_in_closed_set S hN hopen commute_bound i hi p hp

private theorem support_membership_via_ideal_pullback {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (Z D : X.IdealSheafData) (x : ↥X₁)
    (hD : π.base x ∈ ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X))
    (morphism_evaluation_at_points : π.base x ∉ ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X)) :
    x ∈ (((ideal_sheaf_smooth_resolution.ideal_sheaf_data_ker_of_morphism π Z D).support :
      TopologicalSpace.Closeds ↥X₁) : Set ↥X₁) := by
  rw [ideal_sheaf_smooth_resolution.ideal_sheaf_map_support_eq_closure π Z D]
  exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hD morphism_evaluation_at_points))

private theorem point_in_open_set_avoiding_boundary
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) :
    ∀ (i : ℕ), i ≤ S.ideal_sheaf_data_from_embedding.length → ∀ x : ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i),
      (∀ E ∈ S.ideal_sheaf_data_from_embedding.boundary i,
        x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i)) :
          Set ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i))) →
      S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower i x := by
  intro i
  induction i with
  | zero =>
      intro _ x _
      exact S.extend_data_with_ambient.base_point_in_set_zero x
  | succ i ih =>
      intro hi x hx
      have hilt : i < S.ideal_sheaf_data_from_embedding.length := hi
      have continuous_on_ball := S.ideal_sheaf_data_from_embedding.tower_exceptional_list_recurrence i hilt
      have h_extra_43 : S.ideal_sheaf_data_from_embedding.next_ideal_sheaf_data i ∈ S.ideal_sheaf_data_from_embedding.boundary (i + 1) := by
        rw [continuous_on_ball]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
      have hnc : ((S.ideal_sheaf_data_from_embedding.blowup_sequence_step i).base x) ∉
          (((S.ideal_sheaf_data_from_embedding.center i).support :
            TopologicalSpace.Closeds ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i)) : Set ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i)) := by
        intro hmem
        refine hx _ h_extra_43 ?_
        rw [S.ideal_sheaf_data_from_embedding.next_ideal_eq_comap i]
        exact Scheme.IdealSheafData.comap_support_iff.mpr hmem
      refine (S.extend_data_with_ambient.membership_succ_iff i x).mpr ⟨hnc, ?_⟩
      refine ih (Nat.le_of_succ_le hi) ((S.ideal_sheaf_data_from_embedding.blowup_sequence_step i).base x) ?_
      intro E hE hmem
      have h_shift_integrality : AlgebraicGeometry.IsLocallyNoetherian (S.ideal_sheaf_data_from_embedding.blowup_sequence_term (i + 1)) :=
        (hN (i + 1) hi).toIsLocallyNoetherian
      refine hx (ideal_sheaf_smooth_resolution.ideal_sheaf_data_ker_of_morphism (S.ideal_sheaf_data_from_embedding.blowup_sequence_step i) (S.ideal_sheaf_data_from_embedding.center i) E)
        ?_ ?_
      · rw [continuous_on_ball]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨E, hE, rfl⟩))
      · exact @support_membership_via_ideal_pullback (S.ideal_sheaf_data_from_embedding.blowup_sequence_term i) (S.ideal_sheaf_data_from_embedding.blowup_sequence_term (i + 1))
          (S.ideal_sheaf_data_from_embedding.blowup_sequence_step i) h_shift_integrality (S.ideal_sheaf_data_from_embedding.center i) E x hmem hnc

theorem point_in_open_set_avoiding_family
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (i : ℕ) (hi : i ≤ S.edge_length) (x : ↥(S.step_three i))
    (hx : ∀ E ∈ S.boundary_data i, x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.step_three i)) :
      Set ↥(S.step_three i))) :
    S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower i x :=
  point_in_open_set_avoiding_boundary S hN i hi x hx

private theorem comp_of_isos_is_iso {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hu : CategoryTheory.IsIso u) (boolean_component_weight : CategoryTheory.IsIso v) :
    CategoryTheory.IsIso (u ≫ v) := by
  have := hu
  have := boolean_component_weight
  infer_instance

private theorem ring_iso_two_out_of_three {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (boolean_component_weight : CategoryTheory.IsIso v) (huv : CategoryTheory.IsIso (u ≫ v)) :
    CategoryTheory.IsIso u := by
  have := boolean_component_weight
  have := huv
  have h : u = (u ≫ v) ≫ CategoryTheory.inv v := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [h]
  infer_instance

private theorem stalk_map_iso_two_out_of_three {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A)
    (hf : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x))
    (hfg : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (f ≫ g) x)) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap g (f.base x)) := by
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfg
  exact ring_iso_two_out_of_three _ _ hf hfg

private theorem ideal_sheaf_data_eq_of_iso_comap {A B : Scheme.{u}} (φ : A ⟶ B)
    [CategoryTheory.IsIso φ] (I J : B.IdealSheafData)
    (h : I.comap φ = J.comap φ) : I = J := by
  have h2 : (I.comap φ).comap (CategoryTheory.inv φ)
      = (J.comap φ).comap (CategoryTheory.inv φ) := by rw [h]
  rwa [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    CategoryTheory.IsIso.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] at h2

private theorem comap_ideal_sheaf_on_complement {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [TopologicalSpace.NoetherianSpace ↥X₁] :
    (ideal_sheaf_smooth_resolution.ideal_sheaf_data_ker_of_morphism π Z D).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
  have := (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).isEmbedding.toIsInducing.noetherianSpace
  rw [ideal_sheaf_smooth_resolution.pullback_ideal_formula π Z D]
  exact ideal_sheaf_smooth_resolution.ker_comap_subscheme_open_immersion _ _

private theorem open_immersion_from_closed_immersion_data {X X₁ A₀ A₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι₀ : A₀ ⟶ X) (ι₁ : A₁ ⟶ X₁) (m : A₁ ⟶ A₀) (V : X.Opens)
    [AlgebraicGeometry.IsClosedImmersion ι₀] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [CategoryTheory.IsIso (π ∣_ V)]
    (hm : m ≫ ι₀ = ι₁ ≫ π)
    (existence_of_differentiable_determinant_function : (AlgebraicGeometry.Scheme.Hom.ker ι₁).comap (Scheme.Opens.ι (π ⁻¹ᵁ V))
      = ((AlgebraicGeometry.Scheme.Hom.ker ι₀).comap (Scheme.Opens.ι V)).comap (π ∣_ V)) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) := by
  have h_is_closed_immersion : AlgebraicGeometry.IsClosedImmersion ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) :=
    inferInstance
  have from_membership := ideal_sheaf_smooth_resolution.hom_ker_comap_eq_restriction_ker ι₁ (π ⁻¹ᵁ V)
  have transition_matrix_existence := ideal_sheaf_smooth_resolution.hom_ker_comap_eq_restriction_ker ι₀ V
  have hcomp := ideal_sheaf_smooth_resolution.ker_comap_of_open_immersion (ι₁ ∣_ (π ⁻¹ᵁ V)) (π ∣_ V)
  have h_ker_hom : AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V))
      = AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V) := by
    refine ideal_sheaf_data_eq_of_iso_comap (π ∣_ V) _ _ ?_
    rw [hcomp, ← from_membership, existence_of_differentiable_determinant_function, transition_matrix_existence]
  have hle : AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V)
      ≤ AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) := le_of_eq h_ker_hom.symm
  have hfac := AlgebraicGeometry.IsClosedImmersion.lift_fac (ι₀ ∣_ V)
    ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle
  have poly_eval_hypothesis : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
      ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq _ _ _ hfac h_ker_hom
  have hmono : (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
      = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
          ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ := by
    calc (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
        = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (m ≫ ι₀) := CategoryTheory.Category.assoc _ _ _
      _ = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (ι₁ ≫ π) := by rw [hm]
      _ = (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ ι₁) ≫ π :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ Scheme.Opens.ι (π ⁻¹ᵁ V)) ≫ π := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (Scheme.Opens.ι (π ⁻¹ᵁ V) ≫ π) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ ((π ∣_ V) ≫ Scheme.Opens.ι V) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) ≫ Scheme.Opens.ι V :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (ι₀ ∣_ V)) ≫ Scheme.Opens.ι V := by
          rw [hfac]
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ ((ι₀ ∣_ V) ≫ Scheme.Opens.ι V) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (Scheme.Opens.ι (ι₀ ⁻¹ᵁ V) ≫ ι₀) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ :=
          (CategoryTheory.Category.assoc _ _ _).symm
  have hfin := (CategoryTheory.cancel_mono ι₀).mp hmono
  rw [hfin]
  infer_instance

private theorem transition_composition_identity (j : ℕ) :
    S.tower_map_nash_blowing_up_tower j ≫ S.stage_map_to_spec_k j = S.stage_map_to_spec_k (j + 1) := by
  have h := ideal_sheaf_smooth_resolution.blowup_sequence.cosimplicial_object_succ_zeroth_map S.chain_from_embedding j
  rw [affine_embedding_data.stage_map_to_spec_k_simp, affine_embedding_data.stage_map_to_spec_k_simp, h,
    CategoryTheory.Category.assoc]

private theorem filtration_compatibility_composition (i : ℕ) :
    S.telescope_to_zero i ≫ S.tower_subscheme_inclusion 0 ≫ S.stage_map_to_spec_k 0 = S.tower_subscheme_inclusion i ≫ S.stage_map_to_spec_k i := by
  induction i with
  | zero => rw [affine_embedding_data.telescope_to_zero_at_zero, CategoryTheory.Category.id_comp]
  | succ j ih =>
      rw [affine_embedding_data.telescope_to_zero_succ, CategoryTheory.Category.assoc, ih,
        ← CategoryTheory.Category.assoc, S.subscheme_lift_commutes j, CategoryTheory.Category.assoc,
        transition_composition_identity S j]

private theorem vanishing_subscheme_composition_factorization (i : ℕ) :
    S.stage_map_to_Y_ambient_embedding_tower i ≫ indexed_family_pullback_along_sigma = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i ≫ S.stage_map_to_spec_k i := by
  rw [affine_embedding_data.stage_map_to_Y_eq, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, affine_embedding_data.initial_map_commutes,
    ← filtration_compatibility_composition S i]

private theorem stalk_map_is_iso_at_smooth_point
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (j : ℕ) :
    j ≤ S.edge_length → ∀ a : ↥(S.tower_subscheme j),
      S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower j ((S.tower_subscheme_inclusion j).base a) →
      CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (S.telescope_to_zero j) a) := by
  induction j with
  | zero =>
      intro _ a _
      rw [affine_embedding_data.telescope_to_zero_at_zero]
      exact open_immersion_stalk_map_is_iso
        (CategoryTheory.CategoryStruct.id (S.tower_subscheme 0)) a
  | succ j ih =>
      intro hj a ha
      have h_j_lt_w : j < S.edge_length := Nat.lt_of_succ_le hj
      have scheme_noetherian_2 : AlgebraicGeometry.IsNoetherian (S.step_three (j + 1)) := hN (j + 1) hj
      have h_family_bound : TopologicalSpace.NoetherianSpace ↥(S.step_three (j + 1)) := inferInstance
      obtain ⟨hnc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := (S.extend_data_with_ambient.membership_succ_iff j ((S.tower_subscheme_inclusion (j + 1)).base a)).mp ha
      have h_aeval_integral : a ∈ (S.tower_subscheme_inclusion (j + 1) ⁻¹ᵁ
          (S.tower_map_nash_blowing_up_tower j ⁻¹ᵁ (S.center_ideal_data j).support.compl)) := hnc
      have hiso : CategoryTheory.IsIso
          (S.tower_map_nash_blowing_up_tower j ∣_ ((S.center_ideal_data j).support.compl)) :=
        S.extend_data_with_ambient.base_map_restricted_to_opens_is_iso j h_j_lt_w
      have existence_of_differentiable_determinant_function : (AlgebraicGeometry.Scheme.Hom.ker (S.tower_subscheme_inclusion (j + 1))).comap
            (Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower j ⁻¹ᵁ (S.center_ideal_data j).support.compl))
          = ((AlgebraicGeometry.Scheme.Hom.ker (S.tower_subscheme_inclusion j)).comap
              (Scheme.Opens.ι ((S.center_ideal_data j).support.compl))).comap
              (S.tower_map_nash_blowing_up_tower j ∣_ ((S.center_ideal_data j).support.compl)) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, S.tower_ideal_seq_succ j]
        exact comap_ideal_sheaf_on_complement (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j) (S.tower_ideal_seq j)
      have open_immersion_iso : AlgebraicGeometry.IsOpenImmersion
          (Scheme.Opens.ι (S.tower_subscheme_inclusion (j + 1) ⁻¹ᵁ
            (S.tower_map_nash_blowing_up_tower j ⁻¹ᵁ (S.center_ideal_data j).support.compl)) ≫ S.subscheme_lift j) :=
        open_immersion_from_closed_immersion_data (S.tower_map_nash_blowing_up_tower j) (S.tower_subscheme_inclusion j) (S.tower_subscheme_inclusion (j + 1))
          (S.subscheme_lift j) ((S.center_ideal_data j).support.compl) (S.subscheme_lift_commutes j) existence_of_differentiable_determinant_function
      have h2 : CategoryTheory.IsIso
          (AlgebraicGeometry.Scheme.Hom.stalkMap (S.subscheme_lift j) a) :=
        stalk_map_iso_two_out_of_three
          (Scheme.Opens.ι (S.tower_subscheme_inclusion (j + 1) ⁻¹ᵁ
            (S.tower_map_nash_blowing_up_tower j ⁻¹ᵁ (S.center_ideal_data j).support.compl))) (S.subscheme_lift j)
          ⟨a, h_aeval_integral⟩ (open_immersion_stalk_map_is_iso _ _) (open_immersion_stalk_map_is_iso _ _)
      have hb : (S.tower_subscheme_inclusion j).base ((S.subscheme_lift j).base a)
          = (S.tower_map_nash_blowing_up_tower j).base ((S.tower_subscheme_inclusion (j + 1)).base a) := by
        have h := congrArg (fun f : S.tower_subscheme (j + 1) ⟶ S.step_three j => f.base a)
          (S.subscheme_lift_commutes j)
        simpa using h
      have h_option_extension : S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower j ((S.tower_subscheme_inclusion j).base ((S.subscheme_lift j).base a)) := by
        rw [hb]
        exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      have ih_result_4 := ih (Nat.le_of_succ_le hj) ((S.subscheme_lift j).base a) h_option_extension
      rw [affine_embedding_data.telescope_to_zero_succ, AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      exact comp_of_isos_is_iso _ _ ih_result_4 h2

private theorem iso_implies_formally_smooth {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ] : (CommRingCat.Hom.hom ψ).FormallySmooth := by
  have hb : Function.Bijective (CommRingCat.Hom.hom ψ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso ψ
  exact RingHom.FormallySmooth.of_bijective hb

private theorem formally_smooth_cancellation {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ]
    (h : (CommRingCat.Hom.hom (φ ≫ ψ)).FormallySmooth) :
    (CommRingCat.Hom.hom φ).FormallySmooth := by
  have h1 : (φ ≫ ψ) ≫ CategoryTheory.inv ψ = φ := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [← h1, CommRingCat.hom_comp]
  exact RingHom.FormallySmooth.comp h (iso_implies_formally_smooth (CategoryTheory.inv ψ))

theorem smooth_point_avoids_singular_locus [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (hopen : ∀ j < S.edge_length, IsOpen (S.union_of_family j))
    (hsmooth : S.smooth_composite_condition)
    (i : ℕ) (hi : i < S.edge_length) (q : ↥(S.vanishing_subscheme_nash_blowing_up_tower i))
    (hq : S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower i ((S.tower_subscheme_inclusion i).base ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q))) :
    (S.stage_map_to_Y_ambient_embedding_tower i).base q ∉
      ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro hmem
  have h_main_bound_2 : AlgebraicGeometry.IsReduced (S.tower_subscheme i) :=
    S.reduced_at_each_stage hN i (le_of_lt hi)
  have hnl : TopologicalSpace.NoetherianSpace ↥(S.step_three i) := by
    have := hN i (le_of_lt hi)
    infer_instance
  have hna : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i) :=
    S.center_subscheme_noetherian i
  obtain ⟨e, he⟩ := S.reduced_open_isomorphism_exists i hna (hopen i hi)
  have hfi : AlgebraicGeometry.IsOpenImmersion (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i) := by
    rw [← he]
    infer_instance
  have hab : AlgebraicGeometry.IsOpenImmersion S.initial_map_to_Y :=
    ideal_sheaf_smooth_resolution.stratification_open_immersion S
  have hchain := stalk_map_is_iso_at_smooth_point S hN i (le_of_lt hi) ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q) hq
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (S.stage_map_to_Y_ambient_embedding_tower i ≫ indexed_family_pullback_along_sigma) := by
    rw [vanishing_subscheme_composition_factorization S i]
    exact hsmooth i hi
  have h_is_iso_2 : CategoryTheory.IsIso
      (AlgebraicGeometry.Scheme.Hom.stalkMap (S.stage_map_to_Y_ambient_embedding_tower i) q) := by
    have h1 : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap S.initial_map_to_Y
        ((S.telescope_to_zero i).base ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q))) := open_immersion_stalk_map_is_iso _ _
    have h2 : CategoryTheory.IsIso
        (AlgebraicGeometry.Scheme.Hom.stalkMap (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i) q) :=
      open_immersion_stalk_map_is_iso _ _
    rw [affine_embedding_data.stage_map_to_Y_eq, AlgebraicGeometry.Scheme.Hom.stalkMap_comp,
      AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
    exact comp_of_isos_is_iso _ _ (comp_of_isos_is_iso _ _ h1 hchain) h2
  have htop : (S.stage_map_to_Y_ambient_embedding_tower i ≫ indexed_family_pullback_along_sigma).smoothLocus = ⊤ :=
    AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff.mpr aeval_homogeneous_scaling_span_integrality_transcendence
  have h_eval_in_ideal : q ∈ (S.stage_map_to_Y_ambient_embedding_tower i ≫ indexed_family_pullback_along_sigma).smoothLocus := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top q
  have bilinear_form_sub_left := AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mp h_eval_in_ideal
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at bilinear_form_sub_left
  have stalk_map_eq : (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap indexed_family_pullback_along_sigma
      ((S.stage_map_to_Y_ambient_embedding_tower i).base q))).FormallySmooth :=
    formally_smooth_cancellation _ _ bilinear_form_sub_left
  have opaque_X_property_from_group_data : (S.stage_map_to_Y_ambient_embedding_tower i).base q ∈ indexed_family_pullback_along_sigma.smoothLocus :=
    AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mpr stalk_map_eq
  exact hmem opaque_X_property_from_group_data

theorem point_avoids_support_implies_avoids_singular_locus [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (hopen : ∀ j < S.edge_length, IsOpen (S.union_of_family j))
    (hsmooth : S.smooth_composite_condition)
    (i : ℕ) (hi : i < S.edge_length) (q : ↥(S.vanishing_subscheme_nash_blowing_up_tower i))
    (hq : ∀ E ∈ S.boundary_data i,
      (S.tower_subscheme_inclusion i).base ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q) ∉
        ((E.support : TopologicalSpace.Closeds ↥(S.step_three i)) : Set ↥(S.step_three i))) :
    (S.stage_map_to_Y_ambient_embedding_tower i).base q ∉
      ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have h_eval_lift_zero : S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower i ((S.tower_subscheme_inclusion i).base ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q)) :=
    point_in_open_set_avoiding_family S hN i (le_of_lt hi)
      ((S.tower_subscheme_inclusion i).base ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q)) hq
  exact smooth_point_avoids_singular_locus S hN hopen hsmooth i hi q h_eval_lift_zero

end affine_embedding_data

private theorem boundary_points_not_smooth {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    ∀ (i : ℕ), i ≤ S.ideal_sheaf_data_from_embedding.length →
      ∀ E : (S.ideal_sheaf_data_from_embedding.blowup_sequence_term i).IdealSheafData, E ∈ S.ideal_sheaf_data_from_embedding.boundary i →
        ∀ x : ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i), x ∈ (E.support : Set ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i)) →
          ¬ S.extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x _ _
      rw [S.ideal_sheaf_data_from_embedding.boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      have hilt : i < S.ideal_sheaf_data_from_embedding.length := hi
      rw [S.ideal_sheaf_data_from_embedding.tower_exceptional_list_recurrence i hilt, List.mem_append] at hE
      have h_psi_prop_2 := (S.extend_data_with_ambient.membership_succ_iff i x).mp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      rcases hE with hE | hE
      · obtain ⟨E', h_k_exists, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap (S.ideal_sheaf_data_from_embedding.blowup_sequence_step i)).support :
            Set ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (ideal_sheaf_smooth_resolution.comap_ideal_le_ideal_sheaf_map (S.ideal_sheaf_data_from_embedding.blowup_sequence_step i)
              (S.ideal_sheaf_data_from_embedding.center i) E') hx
        have pair_in_set : (S.ideal_sheaf_data_from_embedding.blowup_sequence_step i).base x ∈
            (E'.support : Set ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i)) :=
          open_immersion_smooth_transfer.comap_support_image (S.ideal_sheaf_data_from_embedding.blowup_sequence_step i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' h_k_exists _ pair_in_set h_psi_prop_2.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [S.ideal_sheaf_data_from_embedding.next_ideal_eq_comap i] at hx
        have pair_in_set : (S.ideal_sheaf_data_from_embedding.blowup_sequence_step i).base x ∈
            ((S.ideal_sheaf_data_from_embedding.center i).support : Set ↥(S.ideal_sheaf_data_from_embedding.blowup_sequence_term i)) :=
          open_immersion_smooth_transfer.comap_support_image (S.ideal_sheaf_data_from_embedding.blowup_sequence_step i)
            (S.ideal_sheaf_data_from_embedding.center i) x hx
        exact h_psi_prop_2.1 pair_in_set

theorem boundary_points_not_smooth_public (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (i : ℕ) (hi : i ≤ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length)
    (E : ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i).IdealSheafData)
    (hE : E ∈ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).boundary_data i)
    (x : ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i))
    (hx : x ∈ ((E.support : TopologicalSpace.Closeds
        ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i)) :
      Set ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i))) :
    ¬ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient.generic_point_condition_nash_blowing_up_tower i x :=
  boundary_points_not_smooth (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) i hi E hE
    x hx

theorem preimage_of_supports_in_singular_locus (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    (hopen : ∀ j < (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length,
      IsOpen ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).union_of_family j))
    (commute_bound : (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).support_image_in_closed_set)
    (i : ℕ) (hi : i < (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length) :
    ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫
          (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base ⁻¹'
        (⋃ E ∈ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).boundary_data i,
          ((E.support : TopologicalSpace.Closeds
              ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i)) :
            Set ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i))) ⊆
      ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).stage_map_to_Y_ambient_embedding_tower i).base ⁻¹'
        ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro q hq
  have hq' : ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫
        (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base q ∈
      ⋃ E ∈ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).boundary_data i,
        ((E.support : TopologicalSpace.Closeds
            ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i)) :
          Set ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i)) := hq
  obtain ⟨E, hE, hmem⟩ := Set.mem_iUnion₂.mp hq'
  have hbase : ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫
        (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base q
      = ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base
          (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q) :=
    scheme_comp_base_apply _ _ q
  rw [hbase] at hmem
  have hnc := boundary_points_not_smooth_public A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i (le_of_lt hi) E hE
    (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base
      (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q)) hmem
  have h_extra_30 := (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).base_image_in_closed_set_reduced
    (noetherian_stratification_pieces A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) hopen commute_bound i (le_of_lt hi)
    (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q) hnc
  show ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).stage_map_to_Y_ambient_embedding_tower i).base q ∈
    ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y)
  rw [affine_embedding_data.stage_map_to_Y_eq, scheme_comp_base_apply]
  exact h_extra_30

theorem stratification_main_result (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    (hopen : ∀ j < (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length,
      IsOpen ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).union_of_family j))
    (hsmooth : (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).smooth_composite_condition)
    (commute_bound : (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).support_image_in_closed_set) :
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).preimage_covering_condition := by
  intro i hi
  refine Set.Subset.antisymm ?_
    (preimage_of_supports_in_singular_locus A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma hopen commute_bound i hi)
  intro q hq
  by_contra hcon
  have h_boundary_prop_3 : ∀ E ∈ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).boundary_data i,
      ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base
          (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base q) ∉
        ((E.support : TopologicalSpace.Closeds
            ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i)) :
          Set ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i)) := by
    intro E hE hmem
    refine hcon ?_
    have hb := scheme_comp_base_apply
      ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i)
      ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i) q
    simp only [Set.mem_preimage, hb]
    exact Set.mem_iUnion₂.mpr ⟨E, hE, hmem⟩
  exact (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y
      indexed_family_pullback_along_sigma).point_avoids_support_implies_avoids_singular_locus
    (noetherian_stratification_pieces A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) hopen hsmooth i hi q h_boundary_prop_3 hq

theorem stratification_conclusion (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (hiso : all_stages_open A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (hsmooth : property_holds_ideal_sheaf_smooth_resolution_3 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (h_univ_condition : universally_satisfies_condition A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (commute_bound : property_holds_ideal_sheaf_smooth_resolution_5 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence h_univ_condition) :
    preimage_covering_holds A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  refine stratification_main_result A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma (hiso k Y indexed_family_pullback_along_sigma)
    (hsmooth k Y indexed_family_pullback_along_sigma) ?_
  exact affine_embedding_data.support_condition_from_hypotheses
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) (h_univ_condition k Y indexed_family_pullback_along_sigma) (commute_bound k Y indexed_family_pullback_along_sigma)

end ideal_sheaf_smooth_resolution

end

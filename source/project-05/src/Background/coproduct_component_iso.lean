import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.pushforward_ideal_filtration
import Background.closed_immersion_towers
import Background.stratification_component_image
import Background.filtration_center_data
import Background.nash_blowing_up_tower
import Background.transition_morphism_tower
import Background.affine_embedding_tower
import Background.scheme_iso_vanishing_ideal

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace tower_morphism_structure

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  {S S' : nash_blowing_up_data k Y indexed_family_pullback_along_sigma}

theorem length_le_of_relation (P : tower_morphism_structure S S') {i : ℕ} (hi : i ≤ S.edge_length) : i ≤ S'.edge_length := by
  rw [← P.rank_eq_witness_rank]; exact hi

theorem length_lt_of_relation (P : tower_morphism_structure S S') {i : ℕ} (hi : i < S.edge_length) : i < S'.edge_length := by
  rw [← P.rank_eq_witness_rank]; exact hi

private def coproduct_iso_by_nat_rec (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] :
    ∀ i : ℕ, i ≤ S'.edge_length → (S.partial_sup_colimit i ≅ S'.partial_sup_colimit i) := fun i =>
  Nat.rec (motive := fun n => n ≤ S'.edge_length → (S.partial_sup_colimit n ≅ S'.partial_sup_colimit n))
    (fun _ => eqToIso (S.cover_zero_is_empty.trans S'.cover_zero_is_empty.symm))
    (fun n ih hn => coprod.mapIso (ih (Nat.le_of_succ_le hn))
      (P.affine_cover_subscheme_iso n (lt_of_lt_of_le (Nat.lt_succ_self n) hn))) i

theorem exists_compatible_coproduct_isos (P : tower_morphism_structure S S')
    [AlgebraicGeometry.IsReduced Y] :
    ∃ e : ∀ i : ℕ, i ≤ S'.edge_length → (S.partial_sup_colimit i ≅ S'.partial_sup_colimit i),
      (∀ h : (0 : ℕ) ≤ S'.edge_length,
          (e 0 h).hom = eqToHom (S.cover_zero_is_empty.trans S'.cover_zero_is_empty.symm)) ∧
      (∀ (i : ℕ) (hi : i < S'.edge_length),
          S.coprod_left_inclusion i ≫ (e (i + 1) hi).hom = (e i hi.le).hom ≫ S'.coprod_left_inclusion i) ∧
      (∀ (i : ℕ) (hi : i < S'.edge_length),
          S.coprod_right_inclusion i ≫ (e (i + 1) hi).hom =
            (P.affine_cover_subscheme_iso i hi).hom ≫ S'.coprod_right_inclusion i) := by
  refine ⟨coproduct_iso_by_nat_rec P, fun _ => rfl, ?_, ?_⟩
  · intro i hi
    show (coprod.inl : S.partial_sup_colimit i ⟶ S.partial_sup_colimit i ⨿ S.vanishing_subscheme_nash_blowing_up_tower i) ≫
        coprod.map (coproduct_iso_by_nat_rec P i hi.le).hom (P.affine_cover_subscheme_iso i hi).hom =
      (coproduct_iso_by_nat_rec P i hi.le).hom ≫
        (coprod.inl : S'.partial_sup_colimit i ⟶ S'.partial_sup_colimit i ⨿ S'.vanishing_subscheme_nash_blowing_up_tower i)
    simp
  · intro i hi
    show (coprod.inr : S.vanishing_subscheme_nash_blowing_up_tower i ⟶ S.partial_sup_colimit i ⨿ S.vanishing_subscheme_nash_blowing_up_tower i) ≫
        coprod.map (coproduct_iso_by_nat_rec P i hi.le).hom (P.affine_cover_subscheme_iso i hi).hom =
      (P.affine_cover_subscheme_iso i hi).hom ≫
        (coprod.inr : S'.vanishing_subscheme_nash_blowing_up_tower i ⟶ S'.partial_sup_colimit i ⨿ S'.vanishing_subscheme_nash_blowing_up_tower i)
    simp

def coproduct_component_iso (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.edge_length) : S.partial_sup_colimit i ≅ S'.partial_sup_colimit i :=
  P.exists_compatible_coproduct_isos.choose i hi

theorem coproduct_iso_zero_hom (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y]
    (h : (0 : ℕ) ≤ S'.edge_length) :
    (P.coproduct_component_iso 0 h).hom =
      eqToHom (S.cover_zero_is_empty.trans S'.cover_zero_is_empty.symm) :=
  P.exists_compatible_coproduct_isos.choose_spec.1 h

@[reassoc]
theorem coproduct_iso_compat_structure (P : tower_morphism_structure S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.edge_length) :
    S.coprod_left_inclusion i ≫ (P.coproduct_component_iso (i + 1) hi).hom =
      (P.coproduct_component_iso i hi.le).hom ≫ S'.coprod_left_inclusion i :=
  P.exists_compatible_coproduct_isos.choose_spec.2.1 i hi

@[reassoc]
theorem coproduct_iso_compat_morphism (P : tower_morphism_structure S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.edge_length) :
    S.coprod_right_inclusion i ≫ (P.coproduct_component_iso (i + 1) hi).hom =
      (P.affine_cover_subscheme_iso i hi).hom ≫ S'.coprod_right_inclusion i :=
  P.exists_compatible_coproduct_isos.choose_spec.2.2 i hi

def coproduct_total_iso (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.edge_length) : S.tower_step i ≅ S'.tower_step i :=
  coprod.mapIso (P.stage_iso i hi) (P.coproduct_component_iso i hi)

theorem coproduct_total_iso_hom (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.edge_length) :
    (P.coproduct_total_iso i hi).hom =
      coprod.map (P.stage_iso i hi).hom (P.coproduct_component_iso i hi).hom := rfl

@[reassoc]
theorem coproduct_total_iso_inl_commutes (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.edge_length) :
    (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) ≫ (P.coproduct_total_iso i hi).hom =
      (P.stage_iso i hi).hom ≫ (coprod.inl : S'.tower_subscheme i ⟶ S'.tower_step i) := by
  rw [P.coproduct_total_iso_hom i hi]
  simp

@[reassoc]
theorem coproduct_total_iso_inr_commutes (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.edge_length) :
    (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) ≫ (P.coproduct_total_iso i hi).hom =
      (P.coproduct_component_iso i hi).hom ≫ (coprod.inr : S'.partial_sup_colimit i ⟶ S'.tower_step i) := by
  rw [P.coproduct_total_iso_hom i hi]
  simp

private theorem comap_comap_iso_eq_id {A B : Scheme.{u}} (e : A ≅ B) (I : B.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem comap_comap_iso_eq_id_rev {A B : Scheme.{u}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]

private theorem ideal_sheaf_map_comap_commute {A B A' B' : Scheme.{u}} (eA : A ≅ A') (eB : B ≅ B')
    (u : A ⟶ B) (u' : A' ⟶ B') (hcomm : u ≫ eB.hom = eA.hom ≫ u')
    (J : A'.IdealSheafData) :
    (J.map u').comap eB.hom = (J.comap eA.hom).map u := by
  have hcomm' : u' ≫ eB.inv = eA.inv ≫ u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, eB.hom_inv_id,
      Category.comp_id]
  refine le_antisymm ?_ ?_
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _
      (Scheme.IdealSheafData.le_map_iff_comap_le.mp le_rfl)
  · have key : ((J.comap eA.hom).map u).comap eB.inv ≤ J.map u' := by
      rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm',
        Scheme.IdealSheafData.comap_comp]
      have h2 : (((J.comap eA.hom).map u).comap u).comap eA.inv ≤
          (J.comap eA.hom).comap eA.inv :=
        Scheme.IdealSheafData.comap_mono eA.inv
          (Scheme.IdealSheafData.le_map_iff_comap_le.mp
            (le_rfl : (J.comap eA.hom).map u ≤ (J.comap eA.hom).map u))
      rw [comap_comap_iso_eq_id eA J] at h2
      exact h2
    have h3 : (((J.comap eA.hom).map u).comap eB.inv).comap eB.hom ≤
        (J.map u').comap eB.hom :=
      Scheme.IdealSheafData.comap_mono eB.hom key
    rwa [comap_comap_iso_eq_id_rev eB] at h3

theorem comap_preserves_covering (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.edge_length) :
    (S'.ideal_sheaf_data_def i).comap (P.coproduct_total_iso i hi.le).hom = S.ideal_sheaf_data_def i := by
  have h := ideal_sheaf_map_comap_commute (P.stage_iso i hi.le) (P.coproduct_total_iso i hi.le)
      (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)
      (coprod.inl : S'.tower_subscheme i ⟶ S'.tower_step i)
      (P.coproduct_total_iso_inl_commutes i hi.le) (S'.kernel_ideal_sheaf i)
  rw [P.opens_sheaf_comap i hi] at h
  exact h

private theorem presentation_transition_compatibility (P : tower_morphism_structure S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.edge_length) :
    (P.coproduct_total_iso (i + 1) hi).hom ≫ S'.cover_map_nash_blowing_up_tower i
      = S.cover_map_nash_blowing_up_tower i ≫ (P.coproduct_total_iso i hi.le).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [P.coproduct_total_iso_inl_commutes_assoc (i + 1) hi, S'.tower_map_inl_commutes i, S.left_inclusion_commutes_with_transition_postcomposed i,
      P.coproduct_total_iso_inl_commutes i hi.le]
    exact P.stage_iso_succ_compatibility_assoc i hi _
  · refine S.coproduct_epimality_at_succ i ?_ ?_
    · rw [P.coproduct_total_iso_inr_commutes_assoc (i + 1) hi, P.coproduct_iso_compat_structure_assoc i hi,
        S'.coprod_left_then_right_commutes i, S.coprod_left_right_commutes_postcompose i,
        P.coproduct_total_iso_inr_commutes i hi.le]
    · rw [P.coproduct_total_iso_inr_commutes_assoc (i + 1) hi, P.coproduct_iso_compat_morphism_assoc i hi,
        S'.right_inclusion_commutes_with_transition i, S.right_inclusion_commutes_with_transition_postcomposed i,
        P.coproduct_total_iso_inl_commutes i hi.le]
      exact P.affine_cover_subscheme_iso_commutes_assoc i hi _

theorem irreducible_component_specialization (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.tower_center_condition) (h' : S'.tower_center_condition) :
    (S.mk_tower_structure h).filtration_isomorphic (S'.mk_tower_structure h') := by
  refine ⟨P.rank_eq_witness_rank, fun i hi => P.coproduct_total_iso i (P.length_le_of_relation hi), ?_, ?_, ?_⟩
  · show (P.coproduct_total_iso 0 (Nat.zero_le _)).hom ≫ S'.base_case_iso_choice.hom = S.base_case_iso_choice.hom
    refine coprod.hom_ext ?_ ?_
    · rw [P.coproduct_total_iso_inl_commutes_assoc 0 (Nat.zero_le _), S'.coprod_inl_retracts_to_iso,
        S.coprod_inl_retracts_to_iso]
      exact P.stage_iso_zero_compatibility
    · have hB : IsInitial (S.partial_sup_colimit 0) := initialIsInitial
      exact hB.hom_ext _ _
  · intro i hi
    rw [component_zero_eq S' h' i, component_zero_eq S h i]
    exact P.presentation_transition_compatibility i (P.length_lt_of_relation hi)
  · intro i hi
    exact P.comap_preserves_covering i (P.length_lt_of_relation hi)

theorem generic_point_specialization_across_presentations (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.tower_center_condition) (h' : S'.tower_center_condition) :
    (S.to_scheme_morphism h).filtration_isomorphic (S'.to_scheme_morphism h') :=
  (P.irreducible_component_specialization h h').cover_refinement

end tower_morphism_structure

end ideal_sheaf_smooth_resolution

end

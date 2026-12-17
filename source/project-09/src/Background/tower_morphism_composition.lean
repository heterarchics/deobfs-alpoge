import Mathlib
import Background.scheme_ideal_coprod
import Background.cosimplicial_transitions
import Background.single_step_resolution
import Background.center_subscheme_telescope
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace affine_embedding_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)

def support_image_in_closed_set : Prop :=
  ∀ i, i < S.edge_length → ∀ p : ↥(S.tower_subscheme i),
    p ∈ (((S.kernel_ideal_sheaf i).support : TopologicalSpace.Closeds ↥(S.tower_subscheme i)) :
        Set ↥(S.tower_subscheme i)) →
      (S.telescope_to_zero i ≫ S.initial_map_to_Y).base p ∈
        ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def tower_morphism_composition (j : ℕ) : S.tower_step j ⟶ Y :=
  Nat.rec (motive := fun j => S.tower_step j ⟶ Y) S.base_case_iso_choice.hom
    (fun j ih => S.cover_map_nash_blowing_up_tower j ≫ ih) j

@[simp] theorem tower_morphism_at_zero : S.tower_morphism_composition 0 = S.base_case_iso_choice.hom := rfl

@[simp] theorem tower_morphism_succ_ambient_embedding_tower (j : ℕ) :
    S.tower_morphism_composition (j + 1) = S.cover_map_nash_blowing_up_tower j ≫ S.tower_morphism_composition j := rfl

theorem tower_morphism_eq_construction (h : S.tower_center_condition) (j : ℕ) :
    S.tower_morphism_composition j = (S.mk_tower_structure h).stratum_inclusion j := by
  induction j with
  | zero =>
      show S.base_case_iso_choice.hom = (S.mk_tower_structure h).stratum_inclusion 0
      rw [(S.mk_tower_structure h).tower_iso_zero_at_zero]
      rfl
  | succ j ih =>
      have hb : (S.mk_tower_structure h).blowup_sequence_step j = S.cover_map_nash_blowing_up_tower j := S.tower_functor_map j
      rw [tower_morphism_succ_ambient_embedding_tower, ih, (S.mk_tower_structure h).cosimplicial_object_succ_zeroth_map, hb]
      rfl

theorem coprod_inl_composed_with_tower_morphism (j : ℕ) :
    (coprod.inl : S.tower_subscheme j ⟶ S.tower_step j) ≫ S.tower_morphism_composition j =
      S.telescope_to_zero j ≫ S.initial_map_to_Y := by
  induction j with
  | zero =>
      show (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom
          = 𝟙 (S.tower_subscheme 0) ≫ S.initial_map_to_Y
      rw [Category.id_comp, initial_map_to_Y_eq]
  | succ j ih =>
      rw [tower_morphism_succ_ambient_embedding_tower, ← Category.assoc, S.tower_map_inl_commutes j, Category.assoc, ih,
        telescope_to_zero_succ, Category.assoc]

theorem support_condition_from_hypotheses (h : S.tower_center_condition)
    (hc : S.closed_set_membership h) : S.support_image_in_closed_set := by
  intro i hi p hp
  have : AlgebraicGeometry.QuasiCompact (S.kernel_ideal_sheaf i).subschemeι := inferInstance
  have : AlgebraicGeometry.QuasiCompact
      ((S.kernel_ideal_sheaf i).subschemeι ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) :=
    inferInstance
  have hcomap : (S.ideal_sheaf_data_def i).comap (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)
      = S.kernel_ideal_sheaf i := by
    have hk := coprod_inl_ker_comap_eq_ker (Y := S.partial_sup_colimit i) (S.kernel_ideal_sheaf i).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hk
    exact hk
  have hp2 : p ∈ ((S.ideal_sheaf_data_def i).comap
      (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)).support := by
    rw [hcomap]
    exact hp
  have hp3 : (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i).base p
      ∈ (S.ideal_sheaf_data_def i).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.mp hp2
  have hmem := hc i hi _ hp3
  have e : (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) ≫ (S.mk_tower_structure h).stratum_inclusion i
      = S.telescope_to_zero i ≫ S.initial_map_to_Y := by
    rw [← S.tower_morphism_eq_construction h i]
    exact S.coprod_inl_composed_with_tower_morphism i
  have key : ((S.mk_tower_structure h).stratum_inclusion i).base
      ((coprod.inl : S.tower_subscheme i ⟶ S.tower_step i).base p)
      = (S.telescope_to_zero i ≫ S.initial_map_to_Y).base p :=
    congrArg (fun g : S.tower_subscheme i ⟶ Y => g.base p) e
  rw [← key]
  exact hmem

end affine_embedding_data

end ideal_sheaf_smooth_resolution

end

import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.flat_ideal_sheaf_pullback
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace blowup_sequence

variable {X : Scheme.{u}}

@[simp]
theorem iso_zero_at_zero_is_identity (s : blowup_sequence X) {i : ℕ} (h : i ≤ i) :
    s.val_tendsto_inf h = 𝟙 (s.blowup_sequence_term i) := by
  rw [s.cosimplicial_object_transition_compat, show ((homOfLE h).op : op i ⟶ op i) = 𝟙 (op i) from rfl, s.is_scalar_tower_map.map_id]

theorem iso_zero_inv_compose_eq_id (s : blowup_sequence X) :
    s.isoZero.inv ≫ s.stratum_inclusion 0 = 𝟙 X := by
  rw [s.tower_iso_zero_at_zero, s.isoZero.inv_hom_id]

theorem iso_zero_inv_comp_transition_zero (s : blowup_sequence X) :
    s.stratum_inclusion 0 ≫ s.isoZero.inv = 𝟙 (s.blowup_sequence_term 0) := by
  rw [s.tower_iso_zero_at_zero, s.isoZero.hom_inv_id]

instance transition_zero_is_iso (s : blowup_sequence X) : IsIso (s.stratum_inclusion 0) := by
  rw [s.tower_iso_zero_at_zero]
  infer_instance

@[reassoc, simp]
theorem pullback_fst_naturality (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullback_stratum_map φ h ≫ pullback.fst φ (s.stratum_inclusion i) = pullback.fst φ (s.stratum_inclusion i') :=
  s.cosimplicial_object_pullback_fst_compat φ h

@[reassoc, simp]
theorem pullback_snd_naturality (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullback_stratum_map φ h ≫ pullback.snd φ (s.stratum_inclusion i) =
      pullback.snd φ (s.stratum_inclusion i') ≫ s.val_tendsto_inf h :=
  s.cosimplicial_object_pullback_snd_compat φ h

private theorem transition_map_refl_eq_id (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a : ℕ} (h : a ≤ a) :
    s.pullback_stratum_map φ h = 𝟙 (pullback φ (s.stratum_inclusion a)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.cosimplicial_object_pullback_fst_compat, Category.id_comp]
  · rw [s.cosimplicial_object_pullback_snd_compat, s.iso_zero_at_zero_is_identity, Category.comp_id, Category.id_comp]

private theorem transition_map_compose (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (hca : c ≤ a) :
    s.pullback_stratum_map φ hca = s.pullback_stratum_map φ hba ≫ s.pullback_stratum_map φ hcb := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.cosimplicial_object_pullback_fst_compat, Category.assoc, s.cosimplicial_object_pullback_fst_compat, s.cosimplicial_object_pullback_fst_compat]
  · rw [s.cosimplicial_object_pullback_snd_compat, Category.assoc, s.cosimplicial_object_pullback_snd_compat, ← Category.assoc,
      s.cosimplicial_object_pullback_snd_compat, Category.assoc, s.cosimplicial_object_transition_compose]

def pullback_diagram (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj i := pullback φ (s.stratum_inclusion i.unop)
  map {_ _} f := s.pullback_stratum_map φ (leOfHom f.unop)
  map_id i := transition_map_refl_eq_id s φ (leOfHom (𝟙 i).unop)
  map_comp {_ _ _} f g :=
    transition_map_compose s φ (leOfHom f.unop) (leOfHom g.unop) (leOfHom (f ≫ g).unop)

@[simp]
theorem pullback_diagram_obj (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    (s.pullback_diagram φ).obj (op i) = pullback φ (s.stratum_inclusion i) := rfl

@[simp]
theorem pullback_diagram_map (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    (s.pullback_diagram φ).map (homOfLE h).op = s.pullback_stratum_map φ h := rfl

theorem pullback_fst_zero_is_iso (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.stratum_inclusion 0)) := by
  have hcomm : (𝟙 X') ≫ φ = (φ ≫ inv (s.stratum_inclusion 0)) ≫ s.stratum_inclusion 0 := by
    simp
  refine ⟨pullback.lift (𝟙 X') (φ ≫ inv (s.stratum_inclusion 0)) hcomm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        pullback.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [pullback.lift_fst]

instance pullback_fst_zero_is_iso_instance (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.stratum_inclusion 0)) :=
  s.pullback_fst_zero_is_iso φ

def pullback_diagram_zero_iso (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.pullback_diagram φ).obj (op 0) ≅ X' :=
  @asIso Scheme.{u} _ _ _ (pullback.fst φ (s.stratum_inclusion 0)) (s.pullback_fst_zero_is_iso φ)

@[simp]
theorem pullback_diagram_zero_iso_hom (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.pullback_diagram_zero_iso φ).hom = pullback.fst φ (s.stratum_inclusion 0) := rfl

theorem is_pullback_succ_square (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    IsPullback (pullback.snd φ (s.stratum_inclusion (i + 1))) (s.pullback_stratum_map φ (Nat.le_succ i))
      (s.blowup_sequence_step i) (pullback.snd φ (s.stratum_inclusion i)) := by
  have t : IsPullback (pullback.snd φ (s.stratum_inclusion i)) (pullback.fst φ (s.stratum_inclusion i))
      (s.stratum_inclusion i) φ := (IsPullback.of_hasPullback φ (s.stratum_inclusion i)).flip
  have hfst : s.pullback_stratum_map φ (Nat.le_succ i) ≫ pullback.fst φ (s.stratum_inclusion i)
      = pullback.fst φ (s.stratum_inclusion (i + 1)) := s.cosimplicial_object_pullback_fst_compat φ (Nat.le_succ i)
  have forall_index_leq : s.blowup_sequence_step i ≫ s.stratum_inclusion i = s.stratum_inclusion (i + 1) := by
    rw [s.cosimplicial_object_succ_transition, s.stratum_inclusion_compat]
  have hsnd : pullback.snd φ (s.stratum_inclusion (i + 1)) ≫ s.blowup_sequence_step i
      = s.pullback_stratum_map φ (Nat.le_succ i) ≫ pullback.snd φ (s.stratum_inclusion i) := by
    rw [s.cosimplicial_object_pullback_snd_compat, s.cosimplicial_object_succ_transition]
  have sq : IsPullback (pullback.snd φ (s.stratum_inclusion (i + 1)))
      (s.pullback_stratum_map φ (Nat.le_succ i) ≫ pullback.fst φ (s.stratum_inclusion i))
      (s.blowup_sequence_step i ≫ s.stratum_inclusion i) φ := by
    rw [hfst, forall_index_leq]
    exact (IsPullback.of_hasPullback φ (s.stratum_inclusion (i + 1))).flip
  exact sq.of_bot hsnd t

private theorem center_comap_flat (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) (hi : i < s.length) :
    normalized_blowup ((s.pullback_diagram φ).map (homOfLE (Nat.le_succ i)).op)
      ((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))) :=
  (s.cosimplicial_object_succ_center_commutative i hi).flat_pullback_second_projection_ideal_sheaf (pullback.snd φ (s.stratum_inclusion i))
    (s.is_pullback_succ_square φ i)

def pullback_koszul_complex (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] :
    blowup_sequence X' where
  length := s.length
  is_scalar_tower_map := s.pullback_diagram φ
  isoZero := s.pullback_diagram_zero_iso φ
  center i := (s.center i).comap (pullback.snd φ (s.stratum_inclusion i))
  blowup_map i hi := center_comap_flat s φ i hi

@[simp]
theorem pullback_sequence_length_preserved (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : (s.pullback_koszul_complex φ).length = s.length := rfl

@[simp]
theorem pullback_sequence_terms_are_pullbacks (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.pullback_koszul_complex φ).blowup_sequence_term i = pullback φ (s.stratum_inclusion i) := rfl

@[simp]
theorem pullback_sequence_proj_compatibility (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.pullback_koszul_complex φ).blowup_sequence_step i = s.pullback_stratum_map φ (Nat.le_succ i) := rfl

@[simp]
theorem pullback_sequence_iso_zero (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] :
    (s.pullback_koszul_complex φ).isoZero.hom = pullback.fst φ (s.stratum_inclusion 0) := rfl

@[simp]
theorem pullback_sequence_center_comap (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.pullback_koszul_complex φ).center i = (s.center i).comap (pullback.snd φ (s.stratum_inclusion i)) := rfl

end blowup_sequence

theorem pullback_sequence_relation {X X' : Scheme.{u}} (s : blowup_sequence X) (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : morphism_respects_complexes φ (s.pullback_koszul_complex φ) s := by
  refine ⟨rfl, fun i _ => pullback.snd φ (s.stratum_inclusion i), ?_, ?_, ?_⟩
  · show pullback.snd φ (s.stratum_inclusion 0) ≫ s.isoZero.hom
      = pullback.fst φ (s.stratum_inclusion 0) ≫ φ
    rw [← s.tower_iso_zero_at_zero, pullback.condition]
  · intro i _
    exact s.is_pullback_succ_square φ i
  · intro i _
    rfl

end ideal_sheaf_smooth_resolution

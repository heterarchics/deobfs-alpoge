import Mathlib
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution.blowup_sequence

variable {X : Scheme.{u}}

theorem cosimplicial_object_transition_compat (s : blowup_sequence X) {i i' : ℕ} (h : i ≤ i') :
    s.val_tendsto_inf h = s.is_scalar_tower_map.map (homOfLE h).op := rfl

theorem cosimplicial_object_transition_compose (s : blowup_sequence X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    s.val_tendsto_inf hjl ≫ s.val_tendsto_inf hij = s.val_tendsto_inf (hij.trans hjl) :=
  (s.is_scalar_tower_map.map_comp (homOfLE hjl).op (homOfLE hij).op).symm

theorem cosimplicial_object_transition_refl_id (s : blowup_sequence X) {i : ℕ} (h : i ≤ i) : s.val_tendsto_inf h = 𝟙 (s.blowup_sequence_term i) := by
  rw [cosimplicial_object_transition_compat, show (homOfLE h).op = 𝟙 (op i) from rfl, s.is_scalar_tower_map.map_id]

theorem cosimplicial_object_succ_transition (s : blowup_sequence X) (i : ℕ) :
    s.blowup_sequence_step i = s.val_tendsto_inf (Nat.le_succ i) := rfl

theorem cosimplicial_object_succ_center_commutative (s : blowup_sequence X) (i : ℕ) (h : i < s.length) :
    normalized_blowup (s.blowup_sequence_step i) (s.center i) := s.blowup_map i h

theorem cosimplicial_object_zeroth_map_formula (s : blowup_sequence X) (i : ℕ) :
    s.stratum_inclusion i = s.val_tendsto_inf (Nat.zero_le i) ≫ s.isoZero.hom := rfl

theorem tower_iso_zero_at_zero (s : blowup_sequence X) : s.stratum_inclusion 0 = s.isoZero.hom := by
  rw [cosimplicial_object_zeroth_map_formula, s.cosimplicial_object_transition_refl_id, Category.id_comp]

theorem cosimplicial_object_succ_zeroth_map (s : blowup_sequence X) (i : ℕ) :
    s.stratum_inclusion (i + 1) = s.blowup_sequence_step i ≫ s.stratum_inclusion i := by
  rw [cosimplicial_object_succ_transition]
  exact (s.stratum_inclusion_compat (Nat.le_succ i)).symm

theorem cosimplicial_object_last_map_eq_top (s : blowup_sequence X) : s.top_stratum_inclusion = s.stratum_inclusion s.length := rfl

theorem cosimplicial_object_pullback_fst_compat (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullback_stratum_map φ h ≫ pullback.fst φ (s.stratum_inclusion i) = pullback.fst φ (s.stratum_inclusion i') :=
  Eq.trans (pullback.lift_fst _ _ _) (Category.comp_id _)

theorem cosimplicial_object_pullback_snd_compat (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullback_stratum_map φ h ≫ pullback.snd φ (s.stratum_inclusion i)
      = pullback.snd φ (s.stratum_inclusion i') ≫ s.val_tendsto_inf h :=
  pullback.lift_snd _ _ _

end ideal_sheaf_smooth_resolution.blowup_sequence

import Mathlib
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.diagram_sequence_construction
import Background.diagram_morphism_tower
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace covering_data_ideal_sheaf_smooth_resolution

variable {X X' : Scheme.{u}}

def shift_index_cech_nerve_flat_lift (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (n + 1) => f n + 1

@[simp] theorem shift_index_zero_case (f : ℕ → ℕ) : shift_index_cech_nerve_flat_lift f 0 = 0 := rfl

@[simp] theorem shift_index_succ (f : ℕ → ℕ) (n : ℕ) : shift_index_cech_nerve_flat_lift f (n + 1) = f n + 1 := rfl

def add_one_index (f : ℕ → ℕ) : ℕ → ℕ := fun j => f j + 1

@[simp] theorem add_one_index_apply (f : ℕ → ℕ) (j : ℕ) : add_one_index f j = f j + 1 := rfl

private theorem extended_chain_zero_is_X (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z)
    (d : scheme_tower X) : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_term 0 = X :=
  (scheme_tower.to_sphereLike_obj (scheme_tower.dia_extend Z morphism_evaluation_at_points d) 0).trans
    (scheme_tower.dia_extend_obj_zero Z morphism_evaluation_at_points d)

private theorem extended_chain_succ_is_d (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z)
    (d : scheme_tower X) (n : ℕ) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_term (n + 1) = d.to_sphereLike.blowup_sequence_term n :=
  (scheme_tower.to_sphereLike_obj (scheme_tower.dia_extend Z morphism_evaluation_at_points d) (n + 1)).trans
    ((scheme_tower.dia_extend_obj_succ Z morphism_evaluation_at_points d n).trans (scheme_tower.to_sphereLike_obj d n).symm)

private theorem extended_chain_length_cech_nerve_flat_lift (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z)
    (d : scheme_tower X) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length = d.to_sphereLike.length + 1 := by
  rw [scheme_tower.to_sphereLike_length, scheme_tower.dia_extend_length, scheme_tower.to_sphereLike_length]

private theorem extended_chain_index_bound (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z)
    (d : scheme_tower X) (n : ℕ)
    (h : n + 1 ≤ (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length) : n ≤ d.to_sphereLike.length := by
  rw [extended_chain_length_cech_nerve_flat_lift] at h
  omega

private def extended_chain_morphism {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) :
    ∀ j : ℕ, j ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length →
      ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.blowup_sequence_term j ⟶
        (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_term (shift_index_cech_nerve_flat_lift c.idx j))
  | 0, _ =>
      eqToHom (extended_chain_zero_is_X (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (extended_chain_zero_is_X Z morphism_evaluation_at_points d).symm
  | (n + 1), h =>
      eqToHom (extended_chain_succ_is_d (Z.comap φ) hZ' d' n) ≫
        c.map n (extended_chain_index_bound (Z.comap φ) hZ' d' n h) ≫
        eqToHom (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx n)).symm

private theorem extended_chain_morphism_length_eq {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) :
    shift_index_cech_nerve_flat_lift c.idx (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length =
      (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length := by
  rw [extended_chain_length_cech_nerve_flat_lift, extended_chain_length_cech_nerve_flat_lift, shift_index_succ, c.idx_length_eq]

private theorem extended_chain_morphism_index_lt {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    shift_index_cech_nerve_flat_lift c.idx j < (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length := by
  have hlen' := extended_chain_length_cech_nerve_flat_lift (Z.comap φ) hZ' d'
  have hlen := extended_chain_length_cech_nerve_flat_lift Z morphism_evaluation_at_points d
  rw [hlen'] at hj
  rw [hlen]
  cases j with
  | zero =>
      simp only [shift_index_zero_case]
      omega
  | succ n =>
      have hn : n < d'.to_sphereLike.length := by omega
      have hc := c.idx_lt n hn
      simp only [shift_index_succ]
      omega

private theorem index_map_strictly_monotone {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (ideal_ne_top : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    shift_index_cech_nerve_flat_lift c.idx j < shift_index_cech_nerve_flat_lift c.idx (j + 1) := by
  cases j with
  | zero =>
      simp only [shift_index_zero_case, shift_index_succ]
      omega
  | succ n =>
      have hn : n < d'.to_sphereLike.length := by
        rw [extended_chain_length_cech_nerve_flat_lift] at hj
        omega
      have reduce_polynomial_identity_to_S : c.idx n < c.idx (n + 1) := c.idx_strictly_increasing n hn
      simp only [shift_index_succ]
      omega

private theorem lifted_covering_proj_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) (n : ℕ) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).proj (n + 1) = d.proj n := by
  induction n with
  | zero =>
      rw [scheme_tower.proj_succ (scheme_tower.dia_extend Z morphism_evaluation_at_points d) 0,
        scheme_tower.dia_extend_map_zero Z morphism_evaluation_at_points d,
        scheme_tower.proj_zero_2 (scheme_tower.dia_extend Z morphism_evaluation_at_points d)]
      exact (Category.comp_id _).trans (scheme_tower.proj_zero_2 d).symm
  | succ m ih =>
      rw [scheme_tower.proj_succ (scheme_tower.dia_extend Z morphism_evaluation_at_points d) (m + 1),
        scheme_tower.dia_extend_map_succ Z morphism_evaluation_at_points d m, ih]
      exact (scheme_tower.proj_succ d m).symm

private theorem lifted_covering_zero_is_identity {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion 0 = 𝟙 Y :=
  (scheme_tower.to_sphereLike_proj (scheme_tower.dia_extend Z morphism_evaluation_at_points d) 0).trans
    ((scheme_tower.proj_zero_2 (scheme_tower.dia_extend Z morphism_evaluation_at_points d)).trans rfl)

private theorem lifted_covering_open_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) (n : ℕ) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion (n + 1) = d.to_sphereLike.stratum_inclusion n :=
  (scheme_tower.to_sphereLike_proj (scheme_tower.dia_extend Z morphism_evaluation_at_points d) (n + 1)).trans
    ((lifted_covering_proj_succ Z morphism_evaluation_at_points d n).trans (scheme_tower.to_sphereLike_proj d n).symm)

private theorem eq_to_hom_cancel_cech_nerve_flat_lift_4 {A B : Scheme.{u}} (f : A ⟶ B) (h1 : A = A)
    (h2 : B = B) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem lifted_morphism_zero_is_phi {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    extended_chain_morphism c Z morphism_evaluation_at_points hZ' 0 hj = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem lifted_morphism_succ_eq_map {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (n : ℕ)
    (h : n + 1 ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length)
    (hn : n ≤ d'.to_sphereLike.length) :
    extended_chain_morphism c Z morphism_evaluation_at_points hZ' (n + 1) h = c.map n hn := by
  show eqToHom (extended_chain_succ_is_d (Z.comap φ) hZ' d' n) ≫
      c.map n (extended_chain_index_bound (Z.comap φ) hZ' d' n h) ≫
      eqToHom (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx n)).symm = c.map n hn
  exact eq_to_hom_cancel_cech_nerve_flat_lift_4 (c.map n hn) (extended_chain_succ_is_d (Z.comap φ) hZ' d' n)
    (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx n)).symm

private theorem lifted_morphism_zero_is_pullback {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    IsPullback (extended_chain_morphism c Z morphism_evaluation_at_points hZ' 0 hj)
      ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.stratum_inclusion 0)
      ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion (shift_index_cech_nerve_flat_lift c.idx 0)) φ := by
  have key : IsPullback φ (𝟙 X') (𝟙 X) φ := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  have h1 : extended_chain_morphism c Z morphism_evaluation_at_points hZ' 0 hj = φ := lifted_morphism_zero_is_phi c Z morphism_evaluation_at_points hZ' hj
  have h2 : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.stratum_inclusion 0 = 𝟙 X' :=
    lifted_covering_zero_is_identity (Z.comap φ) hZ' d'
  have h3 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion (shift_index_cech_nerve_flat_lift c.idx 0) = 𝟙 X :=
    lifted_covering_zero_is_identity Z morphism_evaluation_at_points d
  rw [h1, h2, h3]
  exact key

private theorem lifted_morphism_succ_is_pullback {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (n : ℕ)
    (hj : n + 1 ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    IsPullback (extended_chain_morphism c Z morphism_evaluation_at_points hZ' (n + 1) hj)
      ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.stratum_inclusion (n + 1))
      ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion (shift_index_cech_nerve_flat_lift c.idx (n + 1))) φ := by
  have h1 : extended_chain_morphism c Z morphism_evaluation_at_points hZ' (n + 1) hj =
      c.map n (extended_chain_index_bound (Z.comap φ) hZ' d' n hj) :=
    lifted_morphism_succ_eq_map c Z morphism_evaluation_at_points hZ' n hj (extended_chain_index_bound (Z.comap φ) hZ' d' n hj)
  have h2 : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.stratum_inclusion (n + 1) =
      d'.to_sphereLike.stratum_inclusion n := lifted_covering_open_succ (Z.comap φ) hZ' d' n
  have h3 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion (shift_index_cech_nerve_flat_lift c.idx (n + 1)) =
      d.to_sphereLike.stratum_inclusion (c.idx n) := lifted_covering_open_succ Z morphism_evaluation_at_points d (c.idx n)
  rw [h1, h2, h3]
  exact c.isPullback n (extended_chain_index_bound (Z.comap φ) hZ' d' n hj)

private theorem lifted_morphism_is_pullback {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    IsPullback (extended_chain_morphism c Z morphism_evaluation_at_points hZ' j hj)
      ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.stratum_inclusion j)
      ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion (shift_index_cech_nerve_flat_lift c.idx j)) φ := by
  cases j with
  | zero => exact lifted_morphism_zero_is_pullback c Z morphism_evaluation_at_points hZ' _
  | succ n => exact lifted_morphism_succ_is_pullback c Z morphism_evaluation_at_points hZ' n _

private theorem heq_morphism_composition_eq {A' B' A B Y' Y V' V : Scheme.{u}}
    (h_nsmul_succ : A' = Y') (h_finrank_sum_eq : B' = V') (e0 : A = Y) (e1 : B = V)
    {s' : V' ⟶ Y'} {ψ : Y' ⟶ Y} {m : V' ⟶ V} {s : V ⟶ Y}
    (hw : m ≫ s = s' ≫ ψ)
    {L1 : B' ⟶ A'} {L2 : A' ⟶ A} {local_term_lattice_bound : B' ⟶ B} {galois_root_adjoin : B ⟶ A}
    (complexification_tensor_lift : HEq L1 s') (hL2 : HEq L2 ψ) (hR1 : HEq local_term_lattice_bound m) (valuation_compat : HEq galois_root_adjoin s) :
    L1 ≫ L2 = local_term_lattice_bound ≫ galois_root_adjoin := by
  subst h_nsmul_succ
  subst h_finrank_sum_eq
  subst e0
  subst e1
  have h1 : L1 = s' := eq_of_heq complexification_tensor_lift
  have h2 : L2 = ψ := eq_of_heq hL2
  have h3 : local_term_lattice_bound = m := eq_of_heq hR1
  have h4 : galois_root_adjoin = s := eq_of_heq valuation_compat
  rw [h1, h2, h3, h4, hw]

private theorem lifted_covering_gluing_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) (n : ℕ) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_step (n + 1) = d.to_sphereLike.blowup_sequence_step n := by
  rw [scheme_tower.to_sphereLike_map, scheme_tower.to_sphereLike_map, scheme_tower.dia_extend_map_succ]

private theorem lifted_covering_gluing_zero_eq_open {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_step 0 = d.to_sphereLike.stratum_inclusion 0 := by
  rw [scheme_tower.to_sphereLike_map, scheme_tower.dia_extend_map_zero, blowup_sequence.tower_iso_zero_at_zero,
    scheme_tower.to_sphereLike_isoZero]

private theorem lifted_covering_eq_open {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) (m : ℕ) (h : 0 ≤ m) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf h =
      (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion m := by
  rw [blowup_sequence.cosimplicial_object_zeroth_map_formula, scheme_tower.to_sphereLike_isoZero, scheme_tower.dia_extend_iso_zero,
    Iso.refl_hom]
  exact (Category.comp_id _).symm

private theorem lifted_covering_succ_eq {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) (n : ℕ) (h : n + 1 ≤ n + 1 + 1)
    (h' : n ≤ n + 1) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf h = d.to_sphereLike.val_tendsto_inf h' :=
  ((blowup_sequence.cosimplicial_object_succ_transition (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike (n + 1)).symm.trans
      (lifted_covering_gluing_succ Z morphism_evaluation_at_points d n)).trans
    (blowup_sequence.cosimplicial_object_succ_transition d.to_sphereLike n)

private theorem lifted_covering_le_eq {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) {a b : ℕ} (hab : a ≤ b)
    (h : a + 1 ≤ b + 1) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf h = d.to_sphereLike.val_tendsto_inf hab := by
  revert h
  induction b, hab using Nat.le_induction with
  | base =>
      intro h
      exact (blowup_sequence.cosimplicial_object_transition_refl_id (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike h).trans
        (blowup_sequence.cosimplicial_object_transition_refl_id d.to_sphereLike (le_refl a)).symm
  | succ m hm ih =>
      intro h
      have e1 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf (Nat.add_le_add_right hm 1) =
          d.to_sphereLike.val_tendsto_inf hm := ih (Nat.add_le_add_right hm 1)
      have e2 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf (Nat.le_succ (m + 1)) =
          d.to_sphereLike.val_tendsto_inf (Nat.le_succ m) :=
        lifted_covering_succ_eq Z morphism_evaluation_at_points d m (Nat.le_succ (m + 1)) (Nat.le_succ m)
      have eval_rename_sum_inr_eq_aeval_map : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf h =
          (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf (Nat.le_succ (m + 1)) ≫
            (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf (Nat.add_le_add_right hm 1) :=
        (blowup_sequence.cosimplicial_object_transition_compose (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike
          (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1))).symm
      rw [eval_rename_sum_inr_eq_aeval_map, e1, e2]
      exact blowup_sequence.cosimplicial_object_transition_compose d.to_sphereLike hm (Nat.le_succ m)

private theorem step_compatibility {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.blowup_sequence_step j ≫
        extended_chain_morphism c Z morphism_evaluation_at_points hZ' j (le_of_lt hj) =
      extended_chain_morphism c Z morphism_evaluation_at_points hZ' (j + 1) hj ≫
        (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf
          (le_of_lt (index_map_strictly_monotone c Z morphism_evaluation_at_points hZ' j hj)) := by
  cases j with
  | zero =>
      have hlen : 0 ≤ d'.to_sphereLike.length := Nat.zero_le _
      refine heq_morphism_composition_eq (extended_chain_zero_is_X (Z.comap φ) hZ' d')
        (extended_chain_succ_is_d (Z.comap φ) hZ' d' 0)
        (extended_chain_zero_is_X Z morphism_evaluation_at_points d)
        (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx 0))
        ((c.isPullback 0 hlen).w) ?_ ?_ ?_ ?_
      · exact heq_of_eq (lifted_covering_gluing_zero_eq_open (Z.comap φ) hZ' d')
      · exact heq_of_eq (lifted_morphism_zero_is_phi c Z morphism_evaluation_at_points hZ' (le_of_lt hj))
      · exact heq_of_eq (lifted_morphism_succ_eq_map c Z morphism_evaluation_at_points hZ' 0 hj hlen)
      · exact heq_of_eq ((lifted_covering_eq_open Z morphism_evaluation_at_points d (c.idx 0 + 1) (Nat.zero_le _)).trans
          (lifted_covering_open_succ Z morphism_evaluation_at_points d (c.idx 0)))
  | succ n =>
      have hn : n < d'.to_sphereLike.length := by
        have hlen := extended_chain_length_cech_nerve_flat_lift (Z.comap φ) hZ' d'
        omega
      refine heq_morphism_composition_eq (extended_chain_succ_is_d (Z.comap φ) hZ' d' n)
        (extended_chain_succ_is_d (Z.comap φ) hZ' d' (n + 1))
        (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx n))
        (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx (n + 1)))
        ((c.step n hn).symm) ?_ ?_ ?_ ?_
      · exact heq_of_eq (lifted_covering_gluing_succ (Z.comap φ) hZ' d' n)
      · exact heq_of_eq (lifted_morphism_succ_eq_map c Z morphism_evaluation_at_points hZ' n (le_of_lt hj) (le_of_lt hn))
      · exact heq_of_eq (lifted_morphism_succ_eq_map c Z morphism_evaluation_at_points hZ' (n + 1) hj hn)
      · exact heq_of_eq (lifted_covering_le_eq Z morphism_evaluation_at_points d (le_of_lt (c.idx_strictly_increasing n hn))
          (Nat.add_le_add_right (le_of_lt (c.idx_strictly_increasing n hn)) 1))

private theorem comap_eq_to_hom_transport {A A' B B' : Scheme.{u}} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (J : B.IdealSheafData) (K : A.IdealSheafData) (hK : K = J.comap g)
    (J' : A'.IdealSheafData) (six_condition_conjunction_structure : B'.IdealSheafData)
    (h_det_product_inverse : HEq six_condition_conjunction_structure J) (hJ' : HEq J' K) :
    J' = six_condition_conjunction_structure.comap (eqToHom hA ≫ g ≫ eqToHom hB) := by
  subst hA
  subst hB
  have e1 : six_condition_conjunction_structure = J := eq_of_heq h_det_product_inverse
  have e2 : J' = K := eq_of_heq hJ'
  rw [e1, e2, hK]
  simp

private theorem center_comap_compat {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.center j =
      ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center (shift_index_cech_nerve_flat_lift c.idx j)).comap
        (extended_chain_morphism c Z morphism_evaluation_at_points hZ' j (le_of_lt hj)) := by
  cases j with
  | zero =>
      refine comap_eq_to_hom_transport (extended_chain_zero_is_X (Z.comap φ) hZ' d')
        (extended_chain_zero_is_X Z morphism_evaluation_at_points d).symm φ Z (Z.comap φ) rfl
        ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.center 0)
        ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center 0) ?_ ?_
      · exact heq_of_eq ((scheme_tower.to_sphereLike_center (scheme_tower.dia_extend Z morphism_evaluation_at_points d) 0).trans
          (scheme_tower.center_zero_eq_self Z morphism_evaluation_at_points d))
      · exact heq_of_eq
          ((scheme_tower.to_sphereLike_center (scheme_tower.dia_extend (Z.comap φ) hZ' d') 0).trans
            (scheme_tower.center_zero_eq_self (Z.comap φ) hZ' d'))
  | succ n =>
      have hlen : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length
          = d'.to_sphereLike.length + 1 := extended_chain_length_cech_nerve_flat_lift (Z.comap φ) hZ' d'
      have hn' : n < d'.to_sphereLike.length := by omega
      refine comap_eq_to_hom_transport (extended_chain_succ_is_d (Z.comap φ) hZ' d' n)
        (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx n)).symm (c.map n (le_of_lt hn'))
        (d.to_sphereLike.center (c.idx n)) (d'.to_sphereLike.center n) (c.h_comap_eq_center n hn')
        ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.center (n + 1))
        ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center (c.idx n + 1)) ?_ ?_
      · exact heq_of_eq
          ((scheme_tower.to_sphereLike_center (scheme_tower.dia_extend Z morphism_evaluation_at_points d) (c.idx n + 1)).trans
            ((scheme_tower.center_succ_eq_d_center Z morphism_evaluation_at_points d (c.idx n)).trans
              (scheme_tower.to_sphereLike_center d (c.idx n)).symm))
      · exact heq_of_eq
          ((scheme_tower.to_sphereLike_center (scheme_tower.dia_extend (Z.comap φ) hZ' d') (n + 1)).trans
            ((scheme_tower.center_succ_eq_d_center (Z.comap φ) hZ' d' n).trans
              (scheme_tower.to_sphereLike_center d' n).symm))

private theorem center_neq_top {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (ideal_ne_top : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (kernel_nonzero : Z.comap φ ≠ ⊤) (j : ℕ)
    (hj : j < (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.center j ≠ ⊤ := by
  have hlen : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length = d'.to_sphereLike.length + 1 :=
    extended_chain_length_cech_nerve_flat_lift (Z.comap φ) hZ' d'
  cases j with
  | zero =>
      have h0 : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.center 0 = Z.comap φ :=
        (scheme_tower.to_sphereLike_center (scheme_tower.dia_extend (Z.comap φ) hZ' d') 0).trans
          (scheme_tower.center_zero_eq_self (Z.comap φ) hZ' d')
      intro htop
      exact kernel_nonzero (h0.symm.trans htop)
  | succ n =>
      have hn : n < d'.to_sphereLike.length := by omega
      have h1 : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.center (n + 1) =
          d'.to_sphereLike.center n :=
        (scheme_tower.to_sphereLike_center (scheme_tower.dia_extend (Z.comap φ) hZ' d') (n + 1)).trans
          ((scheme_tower.center_succ_eq_d_center (Z.comap φ) hZ' d' n).trans
            (scheme_tower.to_sphereLike_center d' n).symm)
      intro htop
      exact c.boundary_centers_not_top n hn (h1.symm.trans htop)

private theorem center_succ_eq_prev {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) (n : ℕ) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center (n + 1) = d.to_sphereLike.center n :=
  (scheme_tower.to_sphereLike_center (scheme_tower.dia_extend Z morphism_evaluation_at_points d) (n + 1)).trans
    ((scheme_tower.center_succ_eq_d_center Z morphism_evaluation_at_points d n).trans (scheme_tower.to_sphereLike_center d n).symm)

private theorem omitted_support_disjoint {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (i : ℕ)
    (hi : i < (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length)
    (h_ultrafilter_empty : ∀ j : ℕ, j < (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length →
      shift_index_cech_nerve_flat_lift c.idx j ≠ i)
    (z : ↥((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_term i))
    (hz : z ∈ ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion i).base z := by
  have hlen' : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length = d'.to_sphereLike.length + 1 :=
    extended_chain_length_cech_nerve_flat_lift (Z.comap φ) hZ' d'
  have hlen : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length = d.to_sphereLike.length + 1 :=
    extended_chain_length_cech_nerve_flat_lift Z morphism_evaluation_at_points d
  have h0 : shift_index_cech_nerve_flat_lift c.idx 0 ≠ i := h_ultrafilter_empty 0 (by omega)
  rw [shift_index_zero_case] at h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n < d.to_sphereLike.length := by omega
  have idx_neq : ∀ m : ℕ, m < d'.to_sphereLike.length → c.idx m ≠ n := by
    intro m hm hmn
    exact h_ultrafilter_empty (m + 1) (by omega) (by rw [shift_index_succ, hmn])
  have coeff_complex_height_bound : z ∈ (d.to_sphereLike.center n).support := by
    have hz2 := hz
    rw [center_succ_eq_prev Z morphism_evaluation_at_points d n] at hz2
    exact hz2
  intro heq
  refine c.omitted n hn idx_neq z coeff_complex_height_bound x' ?_
  rw [← lifted_covering_open_succ Z morphism_evaluation_at_points d n]
  exact heq

def dia_extend {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (kernel_nonzero : Z.comap φ ≠ ⊤) :
    covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike
      (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike where
  idx := shift_index_cech_nerve_flat_lift c.idx
  map := extended_chain_morphism c Z morphism_evaluation_at_points hZ'
  idx_length_eq := extended_chain_morphism_length_eq c Z morphism_evaluation_at_points hZ'
  idx_lt := extended_chain_morphism_index_lt c Z morphism_evaluation_at_points hZ'
  idx_strictly_increasing := index_map_strictly_monotone c Z morphism_evaluation_at_points hZ'
  isPullback := lifted_morphism_is_pullback c Z morphism_evaluation_at_points hZ'
  step := step_compatibility c Z morphism_evaluation_at_points hZ'
  h_comap_eq_center := center_comap_compat c Z morphism_evaluation_at_points hZ'
  boundary_centers_not_top := center_neq_top c Z morphism_evaluation_at_points hZ' kernel_nonzero
  omitted := omitted_support_disjoint c Z morphism_evaluation_at_points hZ'

private def chain_map_with_eqToHom {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.to_sphereLike.length) :
    d'.to_sphereLike.blowup_sequence_term j ⟶ (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_term (add_one_index c.idx j) :=
  c.map j hj ≫ eqToHom (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx j)).symm

private theorem idx_length_eq_target_length {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) :
    add_one_index c.idx d'.to_sphereLike.length = (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length := by
  rw [add_one_index_apply, extended_chain_length_cech_nerve_flat_lift, c.idx_length_eq]

private theorem idx_lt_target_length {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.to_sphereLike.length) :
    add_one_index c.idx j < (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length := by
  have hlen : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length = d.to_sphereLike.length + 1 :=
    extended_chain_length_cech_nerve_flat_lift Z morphism_evaluation_at_points d
  have hc : c.idx j < d.to_sphereLike.length := c.idx_lt j hj
  rw [hlen, add_one_index_apply]
  omega

private theorem idx_strictly_monotone {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (ideal_ne_top : normalized_blowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.to_sphereLike.length) :
    add_one_index c.idx j < add_one_index c.idx (j + 1) := by
  have h : c.idx j < c.idx (j + 1) := c.idx_strictly_increasing j hj
  simp only [add_one_index_apply]
  omega

private theorem chain_map_is_pullback_cech_nerve_flat_lift_3 {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.to_sphereLike.length) :
    IsPullback (chain_map_with_eqToHom c Z morphism_evaluation_at_points j hj) (d'.to_sphereLike.stratum_inclusion j)
      ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion (add_one_index c.idx j)) φ := by
  have h1 : chain_map_with_eqToHom c Z morphism_evaluation_at_points j hj = c.map j hj := by
    show c.map j hj ≫ 𝟙 (d.to_sphereLike.blowup_sequence_term (c.idx j)) = c.map j hj
    simp
  have h2 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion (add_one_index c.idx j) =
      d.to_sphereLike.stratum_inclusion (c.idx j) := lifted_covering_open_succ Z morphism_evaluation_at_points d (c.idx j)
  rw [h1, h2]
  exact c.isPullback j hj

private theorem comp_eqToHom_refl {A B : Scheme.{u}} (f : A ⟶ B) (h : B = B) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

private theorem chain_map_eq_c_map {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.to_sphereLike.length) :
    chain_map_with_eqToHom c Z morphism_evaluation_at_points j hj = c.map j hj :=
  comp_eqToHom_refl (c.map j hj) (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx j)).symm

private theorem chain_step_compat {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.to_sphereLike.length) :
    d'.to_sphereLike.blowup_sequence_step j ≫ chain_map_with_eqToHom c Z morphism_evaluation_at_points j (le_of_lt hj) =
      chain_map_with_eqToHom c Z morphism_evaluation_at_points (j + 1) hj ≫
        (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf
          (le_of_lt (idx_strictly_monotone c Z morphism_evaluation_at_points j hj)) := by
  have h1 : chain_map_with_eqToHom c Z morphism_evaluation_at_points j (le_of_lt hj) = c.map j (le_of_lt hj) :=
    chain_map_eq_c_map c Z morphism_evaluation_at_points j (le_of_lt hj)
  have h2 : chain_map_with_eqToHom c Z morphism_evaluation_at_points (j + 1) hj = c.map (j + 1) hj :=
    chain_map_eq_c_map c Z morphism_evaluation_at_points (j + 1) hj
  have h_equiv : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.val_tendsto_inf
        (le_of_lt (idx_strictly_monotone c Z morphism_evaluation_at_points j hj)) =
      d.to_sphereLike.val_tendsto_inf (le_of_lt (c.idx_strictly_increasing j hj)) :=
    lifted_covering_le_eq Z morphism_evaluation_at_points d (le_of_lt (c.idx_strictly_increasing j hj))
      (le_of_lt (idx_strictly_monotone c Z morphism_evaluation_at_points j hj))
  rw [h1, h2, h_equiv]
  exact c.step j hj

private theorem comap_eqToHom_right_transport {A B B' : Scheme.{u}} (hB : B = B') (g : A ⟶ B)
    (J : B.IdealSheafData) (J' : B'.IdealSheafData) (K : A.IdealSheafData)
    (hK : K = J.comap g) (left_kernel_of_one_minus_eps : HEq J' J) :
    K = J'.comap (g ≫ eqToHom hB) := by
  subst hB
  have h1 : J' = J := eq_of_heq left_kernel_of_one_minus_eps
  subst h1
  rw [hK]
  simp

private theorem center_eq_comap_of_covering {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (j : ℕ) (hj : j < d'.to_sphereLike.length) :
    d'.to_sphereLike.center j =
      ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center (add_one_index c.idx j)).comap
        (chain_map_with_eqToHom c Z morphism_evaluation_at_points j (le_of_lt hj)) := by
  have hc : d'.to_sphereLike.center j =
      (d.to_sphereLike.center (c.idx j)).comap (c.map j (le_of_lt hj)) := c.h_comap_eq_center j hj
  have left_kernel_of_one_minus_eps : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center (c.idx j + 1) =
      d.to_sphereLike.center (c.idx j) :=
    (scheme_tower.to_sphereLike_center (scheme_tower.dia_extend Z morphism_evaluation_at_points d) (c.idx j + 1)).trans
      ((scheme_tower.center_succ_eq_d_center Z morphism_evaluation_at_points d (c.idx j)).trans
        (scheme_tower.to_sphereLike_center d (c.idx j)).symm)
  show d'.to_sphereLike.center j =
      ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center (c.idx j + 1)).comap
        (c.map j (le_of_lt hj) ≫ eqToHom (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx j)).symm)
  exact comap_eqToHom_right_transport (extended_chain_succ_is_d Z morphism_evaluation_at_points d (c.idx j)).symm
    (c.map j (le_of_lt hj)) (d.to_sphereLike.center (c.idx j))
    ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center (c.idx j + 1))
    (d'.to_sphereLike.center j) hc (heq_of_eq left_kernel_of_one_minus_eps)

private theorem center_ne_top {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (_Z : X.IdealSheafData)
    (ideal_ne_top : normalized_blowup (𝟙 X) _Z) (j : ℕ) (hj : j < d'.to_sphereLike.length) :
    d'.to_sphereLike.center j ≠ ⊤ := c.boundary_centers_not_top j hj

private theorem omitted_index_base_ne {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) (i : ℕ)
    (hi : i < (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length)
    (h_ultrafilter_empty : ∀ j : ℕ, j < d'.to_sphereLike.length → add_one_index c.idx j ≠ i)
    (z : ↥((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_term i))
    (hz : z ∈ ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion i).base z := by
  have hlen : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.length = d.to_sphereLike.length + 1 :=
    extended_chain_length_cech_nerve_flat_lift Z morphism_evaluation_at_points d
  cases i with
  | zero =>
      intro heq
      have hc0 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center 0 = Z :=
        (scheme_tower.to_sphereLike_center (scheme_tower.dia_extend Z morphism_evaluation_at_points d) 0).trans
          (scheme_tower.center_zero_eq_self Z morphism_evaluation_at_points d)
      have h_z_eq : z ∈ Z.support := by
        rw [hc0] at hz
        exact hz
      have hst : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.stratum_inclusion 0 = 𝟙 X :=
        lifted_covering_zero_is_identity Z morphism_evaluation_at_points d
      have hb : φ.base x' ∈ Z.support := by
        rw [heq, hst]
        exact h_z_eq
      have hmem : x' ∈ (Z.comap φ).support :=
        AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.mpr hb
      exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support
        (Z.comap φ) x' hmem htop
  | succ n =>
      have hn : n < d.to_sphereLike.length := by omega
      have idx_neq : ∀ m : ℕ, m < d'.to_sphereLike.length → c.idx m ≠ n := by
        intro m hm hmn
        exact h_ultrafilter_empty m hm (by rw [add_one_index_apply, hmn])
      have coeff_complex_height_bound : z ∈ (d.to_sphereLike.center n).support := by
        have hz2 := hz
        rw [center_succ_eq_prev Z morphism_evaluation_at_points d n] at hz2
        exact hz2
      intro heq
      refine c.omitted n hn idx_neq z coeff_complex_height_bound x' ?_
      rw [← lifted_covering_open_succ Z morphism_evaluation_at_points d n]
      exact heq

def mk_covering_transformed {φ : X' ⟶ X} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike where
  idx := add_one_index c.idx
  map := chain_map_with_eqToHom c Z morphism_evaluation_at_points
  idx_length_eq := idx_length_eq_target_length c Z morphism_evaluation_at_points
  idx_lt := idx_lt_target_length c Z morphism_evaluation_at_points
  idx_strictly_increasing := idx_strictly_monotone c Z morphism_evaluation_at_points
  isPullback := chain_map_is_pullback_cech_nerve_flat_lift_3 c Z morphism_evaluation_at_points
  step := chain_step_compat c Z morphism_evaluation_at_points
  h_comap_eq_center := center_eq_comap_of_covering c Z morphism_evaluation_at_points
  boundary_centers_not_top := center_ne_top c Z morphism_evaluation_at_points
  omitted := omitted_index_base_ne c Z morphism_evaluation_at_points htop

end covering_data_ideal_sheaf_smooth_resolution

theorem stratification_lift.dia_extend {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : scheme_tower X'}
    {d : scheme_tower X} (h : stratification_lift φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) (kernel_nonzero : Z.comap φ ≠ ⊤) :
    stratification_lift φ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike
      (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike := by
  obtain ⟨c⟩ := h.lift_implies_morphism_exists
  exact (c.dia_extend Z morphism_evaluation_at_points hZ' kernel_nonzero).covering_data_implies_relation

theorem stratification_lift.mk_covering_transformed {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : scheme_tower X'}
    {d : scheme_tower X} (h : stratification_lift φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    stratification_lift φ d'.to_sphereLike (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike := by
  obtain ⟨c⟩ := h.lift_implies_morphism_exists
  exact (c.mk_covering_transformed Z morphism_evaluation_at_points htop).covering_data_implies_relation

private def lift_morphism_sequence {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : scheme_tower X'}
    {d : scheme_tower X} (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z)
    (hZ' : normalized_blowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.to_sphereLike.length → (d'.to_sphereLike.blowup_sequence_term i ⟶ d.to_sphereLike.blowup_sequence_term i)) :
    ∀ i : ℕ, i ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length →
      ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.blowup_sequence_term i ⟶
        (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_term i)
  | 0, _ =>
      eqToHom (covering_data_ideal_sheaf_smooth_resolution.extended_chain_zero_is_X (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (covering_data_ideal_sheaf_smooth_resolution.extended_chain_zero_is_X Z morphism_evaluation_at_points d).symm
  | (n + 1), h =>
      eqToHom (covering_data_ideal_sheaf_smooth_resolution.extended_chain_succ_is_d (Z.comap φ) hZ' d' n) ≫
        σ n (covering_data_ideal_sheaf_smooth_resolution.extended_chain_index_bound (Z.comap φ) hZ' d' n h) ≫
        eqToHom (covering_data_ideal_sheaf_smooth_resolution.extended_chain_succ_is_d Z morphism_evaluation_at_points d n).symm

private theorem lift_morphism_zero_eq_phi {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : scheme_tower X'}
    {d : scheme_tower X} (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z)
    (hZ' : normalized_blowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.to_sphereLike.length → (d'.to_sphereLike.blowup_sequence_term i ⟶ d.to_sphereLike.blowup_sequence_term i))
    (h : 0 ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length) :
    lift_morphism_sequence φ Z morphism_evaluation_at_points hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem lift_morphism_succ_eq_sigma {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : scheme_tower X'}
    {d : scheme_tower X} (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z)
    (hZ' : normalized_blowup (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.to_sphereLike.length → (d'.to_sphereLike.blowup_sequence_term i ⟶ d.to_sphereLike.blowup_sequence_term i)) (n : ℕ)
    (h : n + 1 ≤ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length)
    (hn : n ≤ d'.to_sphereLike.length) :
    lift_morphism_sequence φ Z morphism_evaluation_at_points hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.to_sphereLike.blowup_sequence_term n) ≫ σ n hn ≫ 𝟙 (d.to_sphereLike.blowup_sequence_term n) = σ n hn
  simp

private theorem transformed_iso_zero_is_identity {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.isoZero.hom = 𝟙 Y := by
  rw [scheme_tower.to_sphereLike_isoZero, scheme_tower.dia_extend_iso_zero, Iso.refl_hom]

private theorem eq_to_hom_cancel_ideal_sheaf_smooth_resolution {A B P Q : Scheme.{u}} (nonvanishing_product_lambda_action_and_filtration : P = A) (ring_of_integers_equiv_primitive_recursive_computability : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (left_kernel_of_one_minus_eps : HEq J (𝟙 A)) :
    (eqToHom nonvanishing_product_lambda_action_and_filtration ≫ ψ ≫ eqToHom ring_of_integers_equiv_primitive_recursive_computability.symm) ≫ I = J ≫ ψ := by
  subst nonvanishing_product_lambda_action_and_filtration
  subst ring_of_integers_equiv_primitive_recursive_computability
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq left_kernel_of_one_minus_eps
  rw [h1, h2]
  simp

private theorem transformed_step_zero_eq_original {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.blowup_sequence_step 0 = d.to_sphereLike.isoZero.hom := by
  rw [scheme_tower.to_sphereLike_map, scheme_tower.dia_extend_map_zero, scheme_tower.to_sphereLike_isoZero]

private theorem center_zero_eq_self {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 Y) Z) (d : scheme_tower Y) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center 0 = Z :=
  (scheme_tower.to_sphereLike_center (scheme_tower.dia_extend Z morphism_evaluation_at_points d) 0).trans
    (scheme_tower.center_zero_eq_self Z morphism_evaluation_at_points d)

private theorem is_pullback_of_eq_cech_nerve_flat_lift {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H

theorem morphism_respects_complexes.dia_extend {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : scheme_tower X'}
    {d : scheme_tower X} (h : morphism_respects_complexes φ d'.to_sphereLike d.to_sphereLike) (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X') (Z.comap φ)) :
    morphism_respects_complexes φ (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike
      (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike := by
  obtain ⟨hlen, σ, h0, hpb, center_eq_comap_3⟩ := h
  refine ⟨?_, lift_morphism_sequence φ Z morphism_evaluation_at_points hZ' σ, ?_, ?_, ?_⟩
  · rw [covering_data_ideal_sheaf_smooth_resolution.extended_chain_length_cech_nerve_flat_lift (Z.comap φ) hZ' d',
      covering_data_ideal_sheaf_smooth_resolution.extended_chain_length_cech_nerve_flat_lift Z morphism_evaluation_at_points d, hlen]
  · exact eq_to_hom_cancel_ideal_sheaf_smooth_resolution
      (covering_data_ideal_sheaf_smooth_resolution.extended_chain_zero_is_X (Z.comap φ) hZ' d')
      (covering_data_ideal_sheaf_smooth_resolution.extended_chain_zero_is_X Z morphism_evaluation_at_points d) φ
      ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.isoZero.hom)
      ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.isoZero.hom)
      (heq_of_eq (transformed_iso_zero_is_identity Z morphism_evaluation_at_points d))
      (heq_of_eq (transformed_iso_zero_is_identity (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.to_sphereLike.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.to_sphereLike.isoZero.hom d.to_sphereLike.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact is_pullback_of_eq_cech_nerve_flat_lift (lift_morphism_succ_eq_sigma φ Z morphism_evaluation_at_points hZ' σ 0 hi hz)
          (transformed_step_zero_eq_original (Z.comap φ) hZ' d') (transformed_step_zero_eq_original Z morphism_evaluation_at_points d)
          (lift_morphism_zero_eq_phi φ Z morphism_evaluation_at_points hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length
            = d'.to_sphereLike.length + 1 := covering_data_ideal_sheaf_smooth_resolution.extended_chain_length_cech_nerve_flat_lift (Z.comap φ) hZ' d'
        have hn : n < d'.to_sphereLike.length := by omega
        exact is_pullback_of_eq_cech_nerve_flat_lift (lift_morphism_succ_eq_sigma φ Z morphism_evaluation_at_points hZ' σ (n + 1) hi hn)
          (covering_data_ideal_sheaf_smooth_resolution.lifted_covering_gluing_succ (Z.comap φ) hZ' d' n)
          (covering_data_ideal_sheaf_smooth_resolution.lifted_covering_gluing_succ Z morphism_evaluation_at_points d n)
          (lift_morphism_succ_eq_sigma φ Z morphism_evaluation_at_points hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact covering_data_ideal_sheaf_smooth_resolution.comap_eq_to_hom_transport
          (covering_data_ideal_sheaf_smooth_resolution.extended_chain_zero_is_X (Z.comap φ) hZ' d')
          (covering_data_ideal_sheaf_smooth_resolution.extended_chain_zero_is_X Z morphism_evaluation_at_points d).symm φ Z (Z.comap φ) rfl
          ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.center 0)
          ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center 0)
          (heq_of_eq (center_zero_eq_self Z morphism_evaluation_at_points d))
          (heq_of_eq (center_zero_eq_self (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.length
            = d'.to_sphereLike.length + 1 := covering_data_ideal_sheaf_smooth_resolution.extended_chain_length_cech_nerve_flat_lift (Z.comap φ) hZ' d'
        have hn : n < d'.to_sphereLike.length := by omega
        exact covering_data_ideal_sheaf_smooth_resolution.comap_eq_to_hom_transport
          (covering_data_ideal_sheaf_smooth_resolution.extended_chain_succ_is_d (Z.comap φ) hZ' d' n)
          (covering_data_ideal_sheaf_smooth_resolution.extended_chain_succ_is_d Z morphism_evaluation_at_points d n).symm (σ n hn.le)
          (d.to_sphereLike.center n) (d'.to_sphereLike.center n) (center_eq_comap_3 n hn)
          ((scheme_tower.dia_extend (Z.comap φ) hZ' d').to_sphereLike.center (n + 1))
          ((scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike.center (n + 1))
          (heq_of_eq (covering_data_ideal_sheaf_smooth_resolution.center_succ_eq_prev Z morphism_evaluation_at_points d n))
          (heq_of_eq (covering_data_ideal_sheaf_smooth_resolution.center_succ_eq_prev (Z.comap φ) hZ' d' n))

end ideal_sheaf_smooth_resolution

end

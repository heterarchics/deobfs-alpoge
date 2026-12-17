import Mathlib
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_comap_stalk
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

section section_start_19

variable {X : Scheme.{u}}

theorem global_bound_is_upper_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) :
    B ∈ upperBounds {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} := by
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem global_value_set_bdd_above (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) :
    BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem pointwise_le_sup (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (x : ↥X) :
    ideal_sheaf_order N x ≤ ((global_bound_of_ideal_sheaf N : ℕ) : ℕ∞) := by
  have hxB : ideal_sheaf_order N x ≤ (B : ℕ∞) := hB x
  have h_volume_ne_top : (B : ℕ∞) ≠ ⊤ := by simp
  have kernel_nonzero : ideal_sheaf_order N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    exact h_volume_ne_top (top_le_iff.mp hxB)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp kernel_nonzero
  have hmem : ∃ y : ↥X, (m : ℕ∞) ≤ ideal_sheaf_order N y := ⟨x, hm.le⟩
  have hle : m ≤ global_bound_of_ideal_sheaf N := le_csSup (global_value_set_bdd_above N hB) hmem
  rw [← hm]
  exact_mod_cast hle

theorem sup_le_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) :
    global_bound_of_ideal_sheaf N ≤ B := by
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} ≤ B
  exact csSup_le' (global_bound_is_upper_bound N hB)

theorem sup_attained [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) :
    ∃ x : ↥X, ideal_sheaf_order N x = ((global_bound_of_ideal_sheaf N : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} := global_value_set_bdd_above N hB
  have hnonempty : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥X›
    exact ⟨0, x₀, by simp⟩
  have hmem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨x, hx⟩ := hmem
  have h_ih_result_6 : global_bound_of_ideal_sheaf N = sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} := rfl
  refine ⟨x, ?_⟩
  rw [h_ih_result_6]
  refine le_antisymm ?_ hx
  have hb_ne_zero : ideal_sheaf_order N x ≤ (B : ℕ∞) := hB x
  have hne_top : ideal_sheaf_order N x ≠ ⊤ := by
    intro h
    rw [h] at hb_ne_zero
    simp at hb_ne_zero
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h_mem_ideal_sheaf : n ∈ {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} := ⟨x, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} := le_csSup hbdd h_mem_ideal_sheaf
  calc ideal_sheaf_order N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem sup_level_set_nonempty [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) :
    (ideal_sheaf_vanishing_set N (global_bound_of_ideal_sheaf N)).Nonempty := by
  obtain ⟨x, hx⟩ := sup_attained N hB
  exact ⟨x, (ideal_sheaf_vanishing_set_mem N (global_bound_of_ideal_sheaf N) x).mpr hx.ge⟩

theorem sup_empty_is_zero [IsEmpty ↥X] (N : X.IdealSheafData) :
    global_bound_of_ideal_sheaf N = 0 := by
  have h : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} = 0
  rw [h, h0]

theorem pointwise_lt_above_sup (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) {c : ℕ} (hc : global_bound_of_ideal_sheaf N < c) (x : ↥X) :
    ideal_sheaf_order N x < (c : ℕ∞) := by
  have h1 : ideal_sheaf_order N x ≤ ((global_bound_of_ideal_sheaf N : ℕ) : ℕ∞) := pointwise_le_sup N hB x
  have h2 : ((global_bound_of_ideal_sheaf N : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem level_set_empty_above_sup (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) {c : ℕ} (hc : global_bound_of_ideal_sheaf N < c) :
    ideal_sheaf_vanishing_set N c = ∅ := by
  ext x
  constructor
  · intro hx
    have h1 : (c : ℕ∞) ≤ ideal_sheaf_order N x := (ideal_sheaf_vanishing_set_mem N c x).mp hx
    exact absurd h1 (not_le.mpr (pointwise_lt_above_sup N hB hc x))
  · intro hx
    exact hx.elim

theorem sup_lt_of_empty_level_set (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : ideal_sheaf_vanishing_set N c = ∅) :
    global_bound_of_ideal_sheaf N < c := by
  have key : global_bound_of_ideal_sheaf N ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hx⟩ := hn
    have hlt : ¬ ((c : ℕ∞) ≤ ideal_sheaf_order N x) := by
      intro hcon
      have hmem : x ∈ ideal_sheaf_vanishing_set N c := (ideal_sheaf_vanishing_set_mem N c x).mpr hcon
      rw [h] at hmem
      simp at hmem
    have hnc : n < c := by
      by_contra hcon
      push Not at hcon
      have hcast : (c : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hcon
      exact hlt (le_trans hcast hx)
    omega
  omega

end section_start_19

section section_name_62

variable {X : Scheme.{u}}

theorem subset_bound_is_upper_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    B ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} := by
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem subset_value_set_bdd_above (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem subset_pointwise_le_sup (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (S : Set ↥X) {x : ↥X} (hx : x ∈ S) :
    ideal_sheaf_order N x ≤ ((bound_on_set_of_ideal_sheaf N S : ℕ) : ℕ∞) := by
  have hxB : ideal_sheaf_order N x ≤ (B : ℕ∞) := hB x
  have kernel_nonzero : ideal_sheaf_order N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    simp at hxB
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp kernel_nonzero
  have hmem : m ∈ {n : ℕ | ∃ y ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N y} := ⟨x, hx, hm.le⟩
  have hle : m ≤ bound_on_set_of_ideal_sheaf N S := le_csSup (subset_value_set_bdd_above N hB S) hmem
  rw [← hm]
  exact_mod_cast hle

theorem subset_sup_le_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    bound_on_set_of_ideal_sheaf N S ≤ B := by
  show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} ≤ B
  exact csSup_le' (subset_bound_is_upper_bound N hB S)

theorem subset_sup_attained (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) {S : Set ↥X} (hS : S.Nonempty) :
    ∃ x ∈ S, ideal_sheaf_order N x = ((bound_on_set_of_ideal_sheaf N S : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} := subset_value_set_bdd_above N hB S
  have hnonempty : {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨0, x₀, hx₀, by simp⟩
  obtain ⟨x, hxS, hx⟩ := Nat.sSup_mem hnonempty hbdd
  have h_ih_result_6 : bound_on_set_of_ideal_sheaf N S = sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} := rfl
  refine ⟨x, hxS, ?_⟩
  rw [h_ih_result_6]
  refine le_antisymm ?_ hx
  have hb_ne_zero : ideal_sheaf_order N x ≤ (B : ℕ∞) := hB x
  have hne_top : ideal_sheaf_order N x ≠ ⊤ := by
    intro h
    rw [h] at hb_ne_zero
    simp at hb_ne_zero
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h_mem_ideal_sheaf : n ∈ {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} := ⟨x, hxS, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} := le_csSup hbdd h_mem_ideal_sheaf
  calc ideal_sheaf_order N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem subset_sup_empty_is_zero (N : X.IdealSheafData) :
    bound_on_set_of_ideal_sheaf N (∅ : Set ↥X) = 0 := by
  have h : {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ ideal_sheaf_order N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ ideal_sheaf_order N x} = 0
  rw [h, h0]

theorem sup_val_bounded_by_max_on_set (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x ∈ S, ideal_sheaf_order N x < (c : ℕ∞)) :
    bound_on_set_of_ideal_sheaf N S < c := by
  have key : bound_on_set_of_ideal_sheaf N S ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hxS, hx⟩ := hn
    have hlt : (n : ℕ∞) < (c : ℕ∞) := lt_of_le_of_lt hx (h x hxS)
    have hnc : n < c := by exact_mod_cast hlt
    omega
  omega

theorem pointwise_val_lt_of_sup_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ}
    (hc : bound_on_set_of_ideal_sheaf N S < c) {x : ↥X} (hx : x ∈ S) :
    ideal_sheaf_order N x < (c : ℕ∞) := by
  have h1 : ideal_sheaf_order N x ≤ ((bound_on_set_of_ideal_sheaf N S : ℕ) : ℕ∞) :=
    subset_pointwise_le_sup N hB S hx
  have h2 : ((bound_on_set_of_ideal_sheaf N S : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem sup_val_eq_zero_iff_pointwise_zero (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    bound_on_set_of_ideal_sheaf N S = 0 ↔ ∀ x ∈ S, ideal_sheaf_order N x = 0 := by
  constructor
  · intro h x hx
    have h1 : ideal_sheaf_order N x ≤ ((bound_on_set_of_ideal_sheaf N S : ℕ) : ℕ∞) :=
      subset_pointwise_le_sup N hB S hx
    rw [h] at h1
    have h2 : ideal_sheaf_order N x ≤ (0 : ℕ∞) := by exact_mod_cast h1
    exact nonpos_iff_eq_zero.mp h2
  · intro h
    have select_local_pick_structure : (0 : ℕ) ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} := by
      intro n hn
      obtain ⟨x, hxS, hx⟩ := hn
      rw [h x hxS] at hx
      have quadratic_form_real_part_nonnegativity : (n : ℕ∞) = 0 := nonpos_iff_eq_zero.mp hx
      have hn1 : n = 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity
      omega
    have key : bound_on_set_of_ideal_sheaf N S ≤ 0 := by
      show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x} ≤ 0
      exact csSup_le' select_local_pick_structure
    omega

end section_name_62

section Combination

variable {X : Scheme.{u}}

theorem nonvanishing_locus_sup_inter (A J : X.IdealSheafData) (c : ℕ) :
    ideal_sheaf_vanishing_set (A ⊔ J) c = ideal_sheaf_vanishing_set A c ∩ ideal_sheaf_vanishing_set J c := by
  ext x
  simp only [Set.mem_inter_iff, ideal_sheaf_vanishing_set_mem, ideal_sheaf_order_sup, le_min_iff]

theorem val_pow_sup_smooth (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ) (x : ↥X) :
    ideal_sheaf_order (N ^ m ⊔ I ^ s) x
      = min ((m : ℕ∞) * ideal_sheaf_order N x) ((s : ℕ∞) * ideal_sheaf_order I x) := by
  rw [ideal_sheaf_order_sup, order_function_power k p, order_function_power k p]

theorem nonvanishing_locus_pow_sup_smooth (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    ideal_sheaf_vanishing_set (N ^ m ⊔ I ^ s) (m * s) = ideal_sheaf_vanishing_set N s ∩ ideal_sheaf_vanishing_set I m := by
  rw [nonvanishing_locus_sup_inter, order_scaled_by_power k p N hm s, mul_comm m s,
    order_scaled_by_power k p I hs m]

theorem val_pow_sup_smooth_bound (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ)
    (h : ∀ x ∈ ideal_sheaf_vanishing_set I m, ideal_sheaf_order N x ≤ (s : ℕ∞)) (x : ↥X) :
    ideal_sheaf_order (N ^ m ⊔ I ^ s) x ≤ ((m * s : ℕ) : ℕ∞) := by
  rw [val_pow_sup_smooth k p N I m s x]
  by_cases hx : x ∈ ideal_sheaf_vanishing_set I m
  · refine le_trans (min_le_left _ _) ?_
    have h1 : ideal_sheaf_order N x ≤ (s : ℕ∞) := h x hx
    calc (m : ℕ∞) * ideal_sheaf_order N x ≤ (m : ℕ∞) * (s : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  · refine le_trans (min_le_right _ _) ?_
    have hle : ideal_sheaf_order I x ≤ (m : ℕ∞) :=
      le_of_lt (not_le.mp (fun hc => hx ((ideal_sheaf_vanishing_set_mem I m x).mpr hc)))
    calc (s : ℕ∞) * ideal_sheaf_order I x ≤ (s : ℕ∞) * (m : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]; exact mul_comm _ _

theorem nonvanishing_locus_pow_sup_empty_iff (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    ideal_sheaf_vanishing_set (N ^ m ⊔ I ^ s) (m * s) = ∅ ↔ ∀ x ∈ ideal_sheaf_vanishing_set I m, ideal_sheaf_order N x < (s : ℕ∞) := by
  rw [nonvanishing_locus_pow_sup_smooth k p N I hm hs]
  constructor
  · intro h x hx
    by_contra hcon
    push Not at hcon
    have hmem : x ∈ ideal_sheaf_vanishing_set N s ∩ ideal_sheaf_vanishing_set I m :=
      ⟨(ideal_sheaf_vanishing_set_mem N s x).mpr hcon, hx⟩
    rw [h] at hmem
    exact hmem.elim
  · intro h
    ext x
    constructor
    · intro hx
      exact absurd ((ideal_sheaf_vanishing_set_mem N s x).mp hx.1) (not_le.mpr (h x hx.2))
    · intro hx
      exact hx.elim

end Combination

section section_name_77

variable {X Y : Scheme.{u}}

theorem val_comap_smooth_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (y : ↥Y) :
    ideal_sheaf_order (N.comap h) y ≤ (B : ℕ∞) := by
  rw [smooth_comap_ideal_sheaf_stalk_eq k p h N y]
  exact hB _

theorem sup_val_comap_smooth_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) :
    global_bound_of_ideal_sheaf (N.comap h) ≤ global_bound_of_ideal_sheaf N := by
  show sSup {n : ℕ | ∃ y : ↥Y, (n : ℕ∞) ≤ ideal_sheaf_order (N.comap h) y} ≤ global_bound_of_ideal_sheaf N
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy⟩ := hn
  rw [smooth_comap_ideal_sheaf_stalk_eq k p h N y] at hy
  exact le_csSup (global_value_set_bdd_above N hB) ⟨h.base y, hy⟩

theorem sup_val_nonvanishing_comap_smooth_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N I : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) (m : ℕ) :
    bound_on_set_of_ideal_sheaf (N.comap h) (ideal_sheaf_vanishing_set (I.comap h) m)
      ≤ bound_on_set_of_ideal_sheaf N (ideal_sheaf_vanishing_set I m) := by
  show sSup {n : ℕ | ∃ y ∈ ideal_sheaf_vanishing_set (I.comap h) m, (n : ℕ∞) ≤ ideal_sheaf_order (N.comap h) y}
      ≤ bound_on_set_of_ideal_sheaf N (ideal_sheaf_vanishing_set I m)
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy, hny⟩ := hn
  have hcs : ideal_sheaf_vanishing_set (I.comap h) m = ⇑h.base ⁻¹' ideal_sheaf_vanishing_set I m := smooth_comap_ideal_sheaf_sing_locus_pullback k p h I m
  have hx : h.base y ∈ ideal_sheaf_vanishing_set I m := by
    rw [hcs] at hy
    exact hy
  have add_order_eq_n_2 : ideal_sheaf_order (N.comap h) y = ideal_sheaf_order N (h.base y) := smooth_comap_ideal_sheaf_stalk_eq k p h N y
  rw [add_order_eq_n_2] at hny
  have hmem : n ∈ {n : ℕ | ∃ x ∈ ideal_sheaf_vanishing_set I m, (n : ℕ∞) ≤ ideal_sheaf_order N x} :=
    ⟨h.base y, hx, hny⟩
  exact le_csSup (subset_value_set_bdd_above N hB (ideal_sheaf_vanishing_set I m)) hmem

theorem image_nonvanishing_locus_comap_subset (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) (c : ℕ) :
    ⇑h.base '' ideal_sheaf_vanishing_set (N.comap h) c ⊆ ideal_sheaf_vanishing_set N c := by
  rw [smooth_comap_ideal_sheaf_sing_locus_pullback k p h N c]
  exact Set.image_preimage_subset _ _

theorem comap_nonvanishing_outside_locus (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, ideal_sheaf_order N x ≤ (B : ℕ∞)) {c : ℕ}
    (hc : global_bound_of_ideal_sheaf (N.comap h) < c) (y : ↥Y) :
    h.base y ∉ ideal_sheaf_vanishing_set N c := by
  intro hmem
  have hB' : ∀ z : ↥Y, ideal_sheaf_order (N.comap h) z ≤ (B : ℕ∞) := fun z =>
    val_comap_smooth_le k p h N hB z
  have h1 : (c : ℕ∞) ≤ ideal_sheaf_order N (h.base y) := (ideal_sheaf_vanishing_set_mem N c (h.base y)).mp hmem
  have h2 : (c : ℕ∞) ≤ ideal_sheaf_order (N.comap h) y := by
    rw [smooth_comap_ideal_sheaf_stalk_eq k p h N y]
    exact h1
  have h3 : c ≤ global_bound_of_ideal_sheaf (N.comap h) := by
    show c ≤ sSup {n : ℕ | ∃ z : ↥Y, (n : ℕ∞) ≤ ideal_sheaf_order (N.comap h) z}
    exact le_csSup (global_value_set_bdd_above (N.comap h) hB') ⟨y, h2⟩
  exact absurd hc (not_lt.mpr h3)

end section_name_77

end ideal_sheaf_smooth_resolution

end

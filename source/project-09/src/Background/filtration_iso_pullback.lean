import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.cosimplicial_transitions
import Background.koszul_transition_maps
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace ideal_sheaf_smooth_resolution

namespace blowup_sequence

variable {X : Scheme.{u}}

theorem filtration_identity_at_trivial_bound (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i : ℕ} (h : i ≤ i) :
    s.pullback_stratum_map φ h = 𝟙 (pullback φ (s.stratum_inclusion i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.cosimplicial_object_pullback_fst_compat, Category.id_comp]
  · rw [s.cosimplicial_object_pullback_snd_compat, s.iso_zero_at_zero_is_identity, Category.comp_id, Category.id_comp]

theorem filtration_composition_law (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) :
    s.pullback_stratum_map φ hjl ≫ s.pullback_stratum_map φ hij = s.pullback_stratum_map φ (hij.trans hjl) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.cosimplicial_object_pullback_fst_compat, s.cosimplicial_object_pullback_fst_compat, s.cosimplicial_object_pullback_fst_compat]
  · rw [Category.assoc, s.cosimplicial_object_pullback_snd_compat, ← Category.assoc, s.cosimplicial_object_pullback_snd_compat, Category.assoc,
      s.cosimplicial_object_transition_compose, s.cosimplicial_object_pullback_snd_compat]

private theorem filtration_is_iso_induction (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) (n : ℕ) :
    ∀ (k : ℕ) (h : n ≤ n + k),
      (∀ m, n ≤ m → m < n + k → IsIso (s.pullback_stratum_map φ (Nat.le_succ m))) →
      IsIso (s.pullback_stratum_map φ h) := by
  intro k
  induction k with
  | zero =>
      intro h _
      have fiber_product_construction : s.pullback_stratum_map φ h = 𝟙 (pullback φ (s.stratum_inclusion n)) := s.filtration_identity_at_trivial_bound φ h
      rw [fiber_product_construction]
      infer_instance
  | succ k ih =>
      intro h reduce_polynomial_identity_to_S
      have h1 : IsIso (s.pullback_stratum_map φ (Nat.le_add_right n k)) :=
        ih (Nat.le_add_right n k) (fun m hm main_conjunction_third_group_holds => reduce_polynomial_identity_to_S m hm (by omega))
      have h2 : IsIso (s.pullback_stratum_map φ (Nat.le_succ (n + k))) :=
        reduce_polynomial_identity_to_S (n + k) (Nat.le_add_right n k) (by omega)
      have key : IsIso (s.pullback_stratum_map φ (Nat.le_succ (n + k)) ≫
          s.pullback_stratum_map φ (Nat.le_add_right n k)) := inferInstance
      rw [s.filtration_composition_law φ (Nat.le_add_right n k) (Nat.le_succ (n + k))] at key
      exact key

theorem filtration_is_iso_of_successors (s : blowup_sequence X) {X' : Scheme.{u}} (φ : X' ⟶ X) {n n' : ℕ}
    (h : n ≤ n') (reduce_polynomial_identity_to_S : ∀ m, n ≤ m → m < n' → IsIso (s.pullback_stratum_map φ (Nat.le_succ m))) :
    IsIso (s.pullback_stratum_map φ h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact filtration_is_iso_induction s φ n k h reduce_polynomial_identity_to_S

end blowup_sequence

private theorem ideal_sheaf_empty_support_is_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ x : X, x ∉ I.support) : I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp [h x]

private theorem pullback_iso_implies_is_pullback {P Z A A' : Scheme.{u}} (f : A' ⟶ A) (h : Z ⟶ A)
    (ε : P ≅ pullback f h) {a : P ⟶ Z} {b : P ⟶ A'}
    (ha : ε.hom ≫ pullback.snd f h = a) (hb : ε.hom ≫ pullback.fst f h = b) :
    IsPullback a b h f := by
  refine (IsPullback.of_iso_pullback ⟨?_⟩ ε hb ha).flip
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]

theorem stratification_lift.flat_filtration_refinement {A A' : Scheme.{u}} (f : A' ⟶ A)
    [AlgebraicGeometry.Flat f] {t' : blowup_sequence A'} {t : blowup_sequence A}
    (hpb : stratification_lift f t' t) :
    ∃ (σ : ℕ → ℕ) (g : ∀ j, j ≤ t'.length → (t'.blowup_sequence_term j ⟶ t.blowup_sequence_term (σ j))),
      (∀ j, j < t'.length → σ j < t.length) ∧
      (∀ j, j < t'.length → σ j < σ (j + 1)) ∧
      σ t'.length = t.length ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length),
        IsPullback (g j hj) (t'.stratum_inclusion j) (t.stratum_inclusion (σ j)) f) ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ σ j),
        (∀ m, i ≤ m → m < σ j → ∀ j', j' < t'.length → σ j' ≠ m) →
        IsPullback (g j hj ≫ t.val_tendsto_inf hi) (t'.stratum_inclusion j) (t.stratum_inclusion i) f) ∧
      (∀ (j : ℕ) (hj : j < t'.length) (hσ : σ j + 1 ≤ σ (j + 1)),
        IsPullback (g (j + 1) (Nat.succ_le_of_lt hj) ≫ t.val_tendsto_inf hσ) (t'.blowup_sequence_step j)
          (t.blowup_sequence_step (σ j)) (g j (Nat.le_of_lt hj))) ∧
      (∀ (j : ℕ) (hj : j < t'.length),
        t'.center j = (t.center (σ j)).comap (g j (Nat.le_of_lt hj))) ∧
      (∀ i, i < t.length → (∀ j, j < t'.length → σ j ≠ i) →
        ∀ (P : Scheme.{u}) (q : P ⟶ t.blowup_sequence_term i) (p : P ⟶ A'),
          IsPullback q p (t.stratum_inclusion i) f → (t.center i).comap q = ⊤) := by
  obtain ⟨r, e, h_lt_floor, r_monotone, h_satisfaction, hsupp, hfst, blowup_down, center_eq_comap_3⟩ := hpb
  have hmono : ∀ i j : ℕ, j ≤ t'.length → i ≤ j → r i ≤ r j := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (r_monotone i j hj hlt).le
  have r_le_bound : ∀ j : ℕ, j ≤ t'.length → r j ≤ t.length := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_of_eq h_satisfaction
    · exact (h_lt_floor j hlt).le
  have htop : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      (t.center m).comap (pullback.snd f (t.stratum_inclusion m)) = ⊤ := by
    intro m hm vanishing_set_empty
    refine ideal_sheaf_empty_support_is_top _ ?_
    intro x hx
    obtain ⟨j', hj', h_support_witness⟩ := (hsupp m hm).mp ⟨x, hx⟩
    exact vanishing_set_empty j' hj' h_support_witness
  have hiso : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      IsIso (t.pullback_stratum_map f (Nat.le_succ m)) := by
    intro m hm vanishing_set_empty
    have hb := (t.pullback_koszul_complex f).cosimplicial_object_succ_center_commutative m hm
    rw [blowup_sequence.pullback_sequence_proj_compatibility, blowup_sequence.pullback_sequence_center_comap,
      htop m hm vanishing_set_empty] at hb
    exact hb.is_iso_of_top_admissible
  have hD : ∀ (j : ℕ) (hj : j ≤ t'.length),
      IsPullback ((e j hj).hom ≫ pullback.snd f (t.stratum_inclusion (r j))) (t'.stratum_inclusion j)
        (t.stratum_inclusion (r j)) f := fun j hj =>
    pullback_iso_implies_is_pullback f (t.stratum_inclusion (r j)) (e j hj) rfl (hfst j hj)
  have hE : ∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ r j),
      (∀ m, i ≤ m → m < r j → ∀ j', j' < t'.length → r j' ≠ m) →
      IsPullback (((e j hj).hom ≫ pullback.snd f (t.stratum_inclusion (r j))) ≫ t.val_tendsto_inf hi)
        (t'.stratum_inclusion j) (t.stratum_inclusion i) f := by
    intro j hj i hi vanishing_set_empty
    have i1_heq_i2 : IsIso (t.pullback_stratum_map f hi) := by
      refine blowup_sequence.filtration_is_iso_of_successors t f hi ?_
      intro m hasFDeriv_im_of_hasDerivAt h_fderiv_4
      exact hiso m (lt_of_lt_of_le h_fderiv_4 (r_le_bound j hj)) (fun j' hj' => vanishing_set_empty m hasFDeriv_im_of_hasDerivAt h_fderiv_4 j' hj')
    refine pullback_iso_implies_is_pullback f (t.stratum_inclusion i) ((e j hj) ≪≫ asIso (t.pullback_stratum_map f hi)) ?_ ?_
    · show ((e j hj).hom ≫ t.pullback_stratum_map f hi) ≫ pullback.snd f (t.stratum_inclusion i) = _
      rw [Category.assoc, t.cosimplicial_object_pullback_snd_compat, ← Category.assoc]
    · show ((e j hj).hom ≫ t.pullback_stratum_map f hi) ≫ pullback.fst f (t.stratum_inclusion i) = _
      rw [Category.assoc, t.cosimplicial_object_pullback_fst_compat]
      exact hfst j hj
  have hF : ∀ (j : ℕ) (hj : j < t'.length) (h_sig_le_lam : r j + 1 ≤ r (j + 1)),
      IsPullback
        (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫ pullback.snd f (t.stratum_inclusion (r (j + 1))))
          ≫ t.val_tendsto_inf h_sig_le_lam)
        (t'.blowup_sequence_step j) (t.blowup_sequence_step (r j))
        ((e j (Nat.le_of_lt hj)).hom ≫ pullback.snd f (t.stratum_inclusion (r j))) := by
    intro j hj h_sig_le_lam
    have vanishing_set_empty : ∀ m, r j + 1 ≤ m → m < r (j + 1) → ∀ j', j' < t'.length → r j' ≠ m := by
      intro m hm1 exponential_inverse_for_level_two j' hj' h_support_witness
      rcases Nat.lt_or_ge j j' with hlt | hle
      · have h1 := hmono (j + 1) j' (le_of_lt hj') (Nat.succ_le_of_lt hlt)
        omega
      · have h1 := hmono j' j (le_of_lt hj) hle
        omega
    have s0 := hE (j + 1) (Nat.succ_le_of_lt hj) (r j + 1) h_sig_le_lam vanishing_set_empty
    rw [t'.cosimplicial_object_succ_zeroth_map j, t.cosimplicial_object_succ_zeroth_map (r j)] at s0
    have h_equiv : t.val_tendsto_inf h_sig_le_lam ≫ t.blowup_sequence_step (r j) = t.val_tendsto_inf ((Nat.le_succ (r j)).trans h_sig_le_lam) :=
      t.cosimplicial_object_transition_compose (Nat.le_succ (r j)) h_sig_le_lam
    have hp : (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫
          pullback.snd f (t.stratum_inclusion (r (j + 1)))) ≫ t.val_tendsto_inf h_sig_le_lam) ≫ t.blowup_sequence_step (r j)
        = t'.blowup_sequence_step j ≫ ((e j (Nat.le_of_lt hj)).hom ≫
          pullback.snd f (t.stratum_inclusion (r j))) := by
      simp only [Category.assoc]
      rw [h_equiv, ← Category.assoc (t'.blowup_sequence_step j),
        blowup_down j hj ((Nat.le_succ (r j)).trans h_sig_le_lam), Category.assoc, t.cosimplicial_object_pullback_snd_compat]
    exact IsPullback.of_bot s0 hp (hD j (Nat.le_of_lt hj))
  have hH : ∀ i, i < t.length → (∀ j, j < t'.length → r j ≠ i) →
      ∀ (P : Scheme.{u}) (q : P ⟶ t.blowup_sequence_term i) (p : P ⟶ A'),
        IsPullback q p (t.stratum_inclusion i) f → (t.center i).comap q = ⊤ := by
    intro i hi vanishing_set_empty P q p hsq
    have hw : p ≫ f = q ≫ t.stratum_inclusion i := hsq.w.symm
    let u : P ⟶ pullback f (t.stratum_inclusion i) := pullback.lift p q hw
    have hu2 : u ≫ pullback.snd f (t.stratum_inclusion i) = q := pullback.lift_snd _ _ _
    have hcomp : (t.center i).comap q
        = ((t.center i).comap (pullback.snd f (t.stratum_inclusion i))).comap u := by
      rw [← hu2]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hcomp, htop i hi vanishing_set_empty]
    exact Scheme.IdealSheafData.comap_top u
  exact ⟨r, fun j hj => (e j hj).hom ≫ pullback.snd f (t.stratum_inclusion (r j)),
    h_lt_floor, fun j hj => r_monotone j (j + 1) hj (Nat.lt_succ_self j), h_satisfaction, hD, hE, hF, center_eq_comap_3, hH⟩

end ideal_sheaf_smooth_resolution

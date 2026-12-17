import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.flat_morphism_ideal_sheaf
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {W Y : Scheme.{u}}

private theorem flat_of_is_pullback_right {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Flat h) : AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq.flip hh

private theorem surjective_of_pullback {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Surjective h) : AlgebraicGeometry.Surjective p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) sq.flip hh

theorem flat_surjective_of_truncated_complex_morphism (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] (t : blowup_sequence W) (s : blowup_sequence Y) (L : ℕ)
    (γ : ∀ i : ℕ, i ≤ L → (t.blowup_sequence_term i ⟶ s.blowup_sequence_term i))
    (house_zero_eq_zero_house_function_and_theta_polynomials : γ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hsq : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (γ (i + 1) hi) (t.blowup_sequence_step i) (s.blowup_sequence_step i) (γ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L,
      AlgebraicGeometry.Flat (γ i hi) ∧ AlgebraicGeometry.Surjective (γ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have quotient_module_def_quotient_projection_lift : IsPullback (γ 0 hi) t.isoZero.hom s.isoZero.hom g :=
      (IsPullback.of_horiz_isIso (CommSq.mk house_zero_eq_zero_house_function_and_theta_polynomials.symm)).flip
    exact ⟨flat_of_is_pullback_right quotient_module_def_quotient_projection_lift inferInstance, surjective_of_pullback quotient_module_def_quotient_projection_lift inferInstance⟩
  | succ n ih =>
    intro hi
    have hn : n < L := hi
    obtain ⟨hf, hs⟩ := ih hn.le
    exact ⟨flat_of_is_pullback_right (hsq n hn) hf, surjective_of_pullback (hsq n hn) hs⟩

structure step_iso_data (t₁ t₂ : blowup_sequence W) (s₁ s₂ : blowup_sequence Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ⟶ s₁.blowup_sequence_term i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.blowup_sequence_term i ⟶ s₂.blowup_sequence_term i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ≅ t₂.blowup_sequence_term i)) (i : ℕ) where
  iso : s₁.blowup_sequence_term i ≅ s₂.blowup_sequence_term i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi

structure equivalence_data (g : W ⟶ Y) (t₁ t₂ : blowup_sequence W) (s₁ s₂ : blowup_sequence Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ⟶ s₁.blowup_sequence_term i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.blowup_sequence_term i ⟶ s₂.blowup_sequence_term i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ≅ t₂.blowup_sequence_term i)) : Prop where
  normalized_blowup_4 : ∀ i : ℕ, i < L → normalized_blowup (s₁.blowup_sequence_step i) (s₁.center i)
  normalized_blowup_2 : ∀ i : ℕ, i < L → normalized_blowup (s₂.blowup_sequence_step i) (s₂.center i)
  center_comap_eq_2 : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  center_eq_comap_2 : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  flat_morphism : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  h_indexed_bound_2 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.blowup_sequence_step i) (s₁.blowup_sequence_step i) (γ₁ i hi.le)
  equiv_indexed_bound : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.blowup_sequence_step i) (s₂.blowup_sequence_step i) (γ₂ i hi.le)
  iso_zero_compat_2 : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  iso_zero_compat : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  gamma_surjective : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  blowup_normalized : ∀ i : ℕ, i < L → normalized_blowup (t₁.blowup_sequence_step i) (t₁.center i)
  center_comap : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  zero_hom_compat : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  equiv_condition : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.blowup_sequence_step i = t₁.blowup_sequence_step i ≫ (φ i hi.le).hom

theorem compat_at_zero {g : W ⟶ Y} {t₁ t₂ : blowup_sequence W} {s₁ s₂ : blowup_sequence Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ⟶ s₁.blowup_sequence_term i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.blowup_sequence_term i ⟶ s₂.blowup_sequence_term i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ≅ t₂.blowup_sequence_term i)}
    (hd : equivalence_data g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    ∀ hi : (0 : ℕ) ≤ L,
      γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom = (φ 0 hi).hom ≫ γ₂ 0 hi := by
  intro hi
  have h1 : γ₁ 0 hi ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g := hd.iso_zero_compat_2
  have h2 : γ₂ 0 hi ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g := hd.iso_zero_compat
  have h3 : (φ 0 hi).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom := hd.zero_hom_compat
  have key : (γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom) ≫ s₂.isoZero.hom
      = ((φ 0 hi).hom ≫ γ₂ 0 hi) ≫ s₂.isoZero.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2, ← Category.assoc, h3]
  exact (cancel_mono s₂.isoZero.hom).mp key

def step_iso_data_at_zero {g : W ⟶ Y} {t₁ t₂ : blowup_sequence W} {s₁ s₂ : blowup_sequence Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ⟶ s₁.blowup_sequence_term i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.blowup_sequence_term i ⟶ s₂.blowup_sequence_term i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ≅ t₂.blowup_sequence_term i)}
    (hd : equivalence_data g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    step_iso_data t₁ t₂ s₁ s₂ L γ₁ γ₂ φ 0 where
  iso := s₁.isoZero ≪≫ s₂.isoZero.symm
  compat := compat_at_zero hd

theorem step_iso_data.center_comap_iso {g : W ⟶ Y} {t₁ t₂ : blowup_sequence W} {s₁ s₂ : blowup_sequence Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ⟶ s₁.blowup_sequence_term i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.blowup_sequence_term i ⟶ s₂.blowup_sequence_term i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ≅ t₂.blowup_sequence_term i)}
    (hd : equivalence_data g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : step_iso_data t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    (s₂.center i).comap st.iso.hom = s₁.center i := by
  have := hd.flat_morphism i hi.le
  have := hd.gamma_surjective i hi.le
  refine flat_morphism_ideal_sheaf.flat_surjective_comap_ideal_sheaf_eq_implies_eq (γ₁ i hi.le) _ _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, st.compat hi.le, Scheme.IdealSheafData.comap_comp,
    ← hd.center_eq_comap_2 i hi, hd.center_comap i hi]
  exact hd.center_comap_eq_2 i hi

theorem step_iso_data.exists_iso_at_succ {g : W ⟶ Y} {t₁ t₂ : blowup_sequence W} {s₁ s₂ : blowup_sequence Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ⟶ s₁.blowup_sequence_term i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.blowup_sequence_term i ⟶ s₂.blowup_sequence_term i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ≅ t₂.blowup_sequence_term i)}
    (hd : equivalence_data g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : step_iso_data t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.blowup_sequence_term (i + 1) ≅ s₂.blowup_sequence_term (i + 1),
      e.hom ≫ s₂.blowup_sequence_step i ≫ st.iso.inv = s₁.blowup_sequence_step i := by
  have h2 := (hd.normalized_blowup_2 i hi).lifting_property_iso_invariance st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [step_iso_data.center_comap_iso hd hi st] at h2
  exact (hd.normalized_blowup_4 i hi).admissible_schemes_isomorphic h2

theorem step_iso_data.iso_compat_rewrite {t₁ t₂ : blowup_sequence W} {s₁ s₂ : blowup_sequence Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ⟶ s₁.blowup_sequence_term i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.blowup_sequence_term i ⟶ s₂.blowup_sequence_term i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ≅ t₂.blowup_sequence_term i)}
    {i : ℕ} (st : step_iso_data t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i)
    (e : s₁.blowup_sequence_term (i + 1) ≅ s₂.blowup_sequence_term (i + 1))
    (he : e.hom ≫ s₂.blowup_sequence_step i ≫ st.iso.inv = s₁.blowup_sequence_step i) :
    e.hom ≫ s₂.blowup_sequence_step i = s₁.blowup_sequence_step i ≫ st.iso.hom := by
  rw [← he]
  simp

private def iso_at_zero_from_nat {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x

private theorem iso_at_zero_from_nat_id {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    iso_at_zero_from_nat x 0 hi = x := rfl

private def iso_succ_extension {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x

private theorem iso_succ_extension_at_old {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : iso_succ_extension N e x i hi = e i h := dif_pos h

private theorem iso_succ_extension_at_new {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    iso_succ_extension N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)

private theorem lift_iso_through_morphism {g : W ⟶ Y} {t₁ t₂ : blowup_sequence W} {s₁ s₂ : blowup_sequence Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ⟶ s₁.blowup_sequence_term i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.blowup_sequence_term i ⟶ s₂.blowup_sequence_term i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.blowup_sequence_term i ≅ t₂.blowup_sequence_term i)}
    (hd : equivalence_data g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.blowup_sequence_term i ≅ s₂.blowup_sequence_term i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.blowup_sequence_step i = s₁.blowup_sequence_step i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨iso_at_zero_from_nat (A := fun i : ℕ => s₁.blowup_sequence_term i) (B := fun i : ℕ => s₂.blowup_sequence_term i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [iso_at_zero_from_nat_id]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [iso_at_zero_from_nat_id]
      exact compat_at_zero hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have h_intro_13 : N < L := hN
    obtain ⟨e, h0, h_len, hc⟩ := ih h_intro_13.le
    have h_composite_morphism : γ₁ N h_intro_13.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N h_intro_13.le).hom ≫ γ₂ N h_intro_13.le := hc N (Nat.le_refl N)
    let st : step_iso_data t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => h_composite_morphism }
    obtain ⟨x, hx⟩ := step_iso_data.exists_iso_at_succ hd h_intro_13 st
    have m_squared_vanishing : x.hom ≫ s₂.blowup_sequence_step N = s₁.blowup_sequence_step N ≫ (e N (Nat.le_refl N)).hom :=
      step_iso_data.iso_compat_rewrite st x hx
    refine ⟨iso_succ_extension (A := fun i : ℕ => s₁.blowup_sequence_term i) (B := fun i : ℕ => s₂.blowup_sequence_term i) N e x,
      ?_, ?_, ?_⟩
    · rw [iso_succ_extension_at_old N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [iso_succ_extension_at_old N e x (Nat.succ_le_of_lt h), iso_succ_extension_at_old N e x h.le]
        exact h_len i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [iso_succ_extension_at_new, iso_succ_extension_at_old _ _ _ (Nat.le_refl _)]
        exact m_squared_vanishing
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have epsilon_bound_v2 : i ≤ N := Nat.lt_succ_iff.mp h
        rw [iso_succ_extension_at_old N e x epsilon_bound_v2]
        exact hc i epsilon_bound_v2
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [iso_succ_extension_at_new]
        have ha : (γ₁ (N + 1) h_intro_13 ≫ x.hom) ≫ s₂.blowup_sequence_step N
            = t₁.blowup_sequence_step N ≫ (φ N h_intro_13.le).hom ≫ γ₂ N h_intro_13.le := by
          rw [Category.assoc, m_squared_vanishing, ← Category.assoc, (hd.h_indexed_bound_2 N h_intro_13).w,
            Category.assoc, h_composite_morphism]
        have hb : ((φ (N + 1) h_intro_13).hom ≫ γ₂ (N + 1) h_intro_13) ≫ s₂.blowup_sequence_step N
            = t₁.blowup_sequence_step N ≫ (φ N h_intro_13.le).hom ≫ γ₂ N h_intro_13.le := by
          rw [Category.assoc, (hd.equiv_indexed_bound N h_intro_13).w, ← Category.assoc,
            hd.equiv_condition N h_intro_13, Category.assoc]
        have sum_elim_bounded_approximation_arrays : (s₂.center N).comap
            (t₁.blowup_sequence_step N ≫ (φ N h_intro_13.le).hom ≫ γ₂ N h_intro_13.le)
            = (t₁.center N).comap (t₁.blowup_sequence_step N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.center_eq_comap_2 N h_intro_13, hd.center_comap N h_intro_13]
        have h_locally_principal_4 : locally_principal_ideal ((s₂.center N).comap
            (t₁.blowup_sequence_step N ≫ (φ N h_intro_13.le).hom ≫ γ₂ N h_intro_13.le)) := by
          rw [sum_elim_bounded_approximation_arrays]
          exact (hd.blowup_normalized N h_intro_13).1
        exact (hd.normalized_blowup_2 N h_intro_13).lifting_uniqueness_ideal_sheaf_smooth_resolution h_locally_principal_4 ha hb

theorem morphism_respects_complexes.find_preimage_divisor {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : blowup_sequence W} {s₁ s₂ : blowup_sequence Y}
    (h₁ : morphism_respects_complexes g t₁ s₁) (h₂ : morphism_respects_complexes g t₂ s₂)
    (he : t₁.filtration_isomorphic t₂) : s₁.filtration_isomorphic s₂ := by
  obtain ⟨erase_idx_length, σ₁, h_sigma_4, h_fourth_component, h_last_component⟩ := h₁
  obtain ⟨erase_idx_len, σ₂, h_sigma2, h_sigma2_prop, h_sigma_two⟩ := h₂
  obtain ⟨h_witness_16, φ, phi_bound, h_phi_cond, hφc⟩ := he
  have bilinear_form_sub_left := flat_surjective_of_truncated_complex_morphism g t₁ s₁ t₁.length σ₁ h_sigma_4 h_fourth_component
  have hd : equivalence_data g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi h_witness_16)) φ := by
    refine ⟨fun i hi => s₁.cosimplicial_object_succ_center_commutative i (by omega),
      fun i hi => s₂.cosimplicial_object_succ_center_commutative i (by omega),
      h_last_component, fun i hi => h_sigma_two i (by omega),
      fun i hi => (bilinear_form_sub_left i hi).1, h_fourth_component, fun i hi => h_sigma2_prop i (by omega),
      h_sigma_4, h_sigma2, fun i hi => (bilinear_form_sub_left i hi).2,
      fun i hi => t₁.cosimplicial_object_succ_center_commutative i hi, hφc, phi_bound, h_phi_cond⟩
  obtain ⟨e, h0, h_len, hc⟩ := lift_iso_through_morphism hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact h_len i (by omega)
  · intro i hi
    have h_mem_subring : i < t₁.length := by omega
    exact step_iso_data.center_comap_iso hd h_mem_subring
      { iso := e i h_mem_subring.le, compat := fun _ => hc i h_mem_subring.le }

end ideal_sheaf_smooth_resolution

end

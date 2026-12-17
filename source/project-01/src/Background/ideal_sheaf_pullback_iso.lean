import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.scheme_tower_limits
import Background.single_step_resolution
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem range_composed_with_iso_eq_range {X Y Z : Scheme.{u}} (e : X ≅ Y) (g : Y ⟶ Z) :
    Set.range (e.hom ≫ g).base = Set.range g.base := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.hom.base x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨e.inv.base y, ?_⟩
    show g.base (e.hom.base (e.inv.base y)) = g.base y
    rw [Scheme.inv_hom_apply]

private theorem ideal_sheaf_comap_comap_iso_inv {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem support_anti_mono_ideal_sheaf {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : ↥X)
    (hx : x ∈ J.support) : x ∈ I.support :=
  Scheme.IdealSheafData.support_antitone h hx

private theorem support_point_lifts_subscheme {X : Scheme.{u}} (I : X.IdealSheafData) (x : ↥X)
    (hx : x ∈ I.support) : ∃ z, I.subschemeι.base z = x := by
  have h := Scheme.IdealSheafData.range_subschemeι I
  have hmem : x ∈ Set.range ⇑I.subschemeι := by
    rw [h]
    exact hx
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz⟩

private theorem pullback_surjective_on_range {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (x : ↥X)
    (hx : f.base x ∈ Set.range g.base) : ∃ z, (Limits.pullback.fst f g).base z = x := by
  have h := Scheme.Pullback.range_fst f g
  rw [Set.ext_iff] at h
  exact (h x).mpr hx

private theorem pullback_surjective_on_range_general {X' X S : Scheme.{u}} {g : X' ⟶ X} {s : S ⟶ X}
    {Q : Scheme.{u}} {p : Q ⟶ S} {q : Q ⟶ X'} (h : IsPullback p q s g) (x : ↥S)
    (hx : s.base x ∈ Set.range g.base) : ∃ y : ↥Q, p.base y = x := by
  have h1 : Set.range p.base = Set.range (Limits.pullback.fst s g).base := by
    rw [← h.isoPullback_hom_fst]
    exact range_composed_with_iso_eq_range h.isoPullback _
  obtain ⟨z, hz⟩ := pullback_surjective_on_range s g x hx
  have hmem : x ∈ Set.range p.base := by
    rw [h1]
    exact ⟨z, hz⟩
  exact hmem

def ideal_sheaf_comap_congruence_prop : Prop :=
  ∀ (X Y S T : Scheme.{u}) (π : Y ⟶ X) (Z : X.IdealSheafData), normalized_blowup π Z →
    ∀ f g : S ⟶ X, Z.comap f = Z.comap g →
      ∀ ρ : T ⟶ S, normalized_blowup ρ (Z.comap f) →
        ∀ f' g' : T ⟶ Y, f' ≫ π = ρ ≫ f → g' ≫ π = ρ ≫ g →
          ∀ a : S.IdealSheafData, a.subschemeι ≫ f = a.subschemeι ≫ g →
            ∀ c : T.IdealSheafData,
              ideal_sheaf_data_comap ρ (Z.comap f) * c = a.comap ρ →
              c.subschemeι ≫ f' = c.subschemeι ≫ g'

variable {V P : Scheme.{u}}

structure level_iso_compat (C : blowup_sequence V) (B₁ B₂ : blowup_sequence P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.blowup_sequence_term i ⟶ B₁.blowup_sequence_term i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.blowup_sequence_term i ⟶ B₂.blowup_sequence_term i))
    (a : ∀ i : ℕ, (C.blowup_sequence_term i).IdealSheafData) (i : ℕ) where
  iso : B₁.blowup_sequence_term i ≅ B₂.blowup_sequence_term i
  compat : ∀ hi : i ≤ L,
    (a i).subschemeι ≫ σ₁ i hi = (a i).subschemeι ≫ σ₂ i hi ≫ iso.inv

structure tower_pair_data (f g : V ⟶ P) (C : blowup_sequence V) (B₁ B₂ : blowup_sequence P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.blowup_sequence_term i ⟶ B₁.blowup_sequence_term i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.blowup_sequence_term i ⟶ B₂.blowup_sequence_term i))
    (a : ∀ i : ℕ, (C.blowup_sequence_term i).IdealSheafData) : Prop where
  tower_pair_field :
    (a 0).subschemeι ≫ C.isoZero.hom ≫ f = (a 0).subschemeι ≫ C.isoZero.hom ≫ g
  blowup_sequence_2 : ∀ i : ℕ, i < L → normalized_blowup (B₁.blowup_sequence_step i) (B₁.center i)
  h_normalized_blowup_3 : ∀ i : ℕ, i < L → normalized_blowup (B₂.blowup_sequence_step i) (B₂.center i)
  normalized_blowup_3 : ∀ i : ℕ, i < L → normalized_blowup (C.blowup_sequence_step i) (C.center i)
  tower_index_bound : ∀ i : ℕ, i < L →
    ideal_sheaf_data_comap (C.blowup_sequence_step i) (C.center i) * a (i + 1) = (a i).comap (C.blowup_sequence_step i)
  center_le_a : ∀ i : ℕ, i < L → a i ≤ C.center i
  center_comap_eq_4 : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₁.center i).comap (σ₁ i hi.le)
  center_compat : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₂.center i).comap (σ₂ i hi.le)
  support_condition_2 : ∀ i : ℕ, i < L → ∀ x ∈ (B₁.center i).support,
    (B₁.stratum_inclusion i).base x ∈ Set.range f.base
  term_rmdbus : ∀ i : ℕ, i < L → ∀ x ∈ (B₂.center i).support,
    (B₂.stratum_inclusion i).base x ∈ Set.range g.base
  main_result_122 : ideal_sheaf_comap_congruence_prop.{u}
  lift_consistency : ∀ i : ℕ, i < L → ∀ J : (B₁.blowup_sequence_term i).IdealSheafData,
    (B₁.center i).support ≤ J.support → J ≤ B₁.center i
  ideal_sheaf_lift : ∀ i : ℕ, i < L → ∀ J : (B₂.blowup_sequence_term i).IdealSheafData,
    (B₂.center i).support ≤ J.support → J ≤ B₂.center i
  pullback₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₁ (i + 1) hi) (C.blowup_sequence_step i) (B₁.blowup_sequence_step i) (σ₁ i hi.le)
  pullback₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₂ (i + 1) hi) (C.blowup_sequence_step i) (B₂.blowup_sequence_step i) (σ₂ i hi.le)
  zero₁ : σ₁ 0 (Nat.zero_le _) ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f
  zero₂ : σ₂ 0 (Nat.zero_le _) ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g

variable {f g : V ⟶ P} {C : blowup_sequence V} {B₁ B₂ : blowup_sequence P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.blowup_sequence_term i ⟶ B₁.blowup_sequence_term i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.blowup_sequence_term i ⟶ B₂.blowup_sequence_term i)}
  {a : ∀ i : ℕ, (C.blowup_sequence_term i).IdealSheafData}

theorem tower_pair_data.sigma1_surjective_on_support (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₁.blowup_sequence_term i)) (hx : x ∈ (B₁.center i).support) :
    ∃ y : ↥(C.blowup_sequence_term i), (σ₁ i hi.le).base y = x := by
  have hsq : IsPullback (σ₁ i hi.le) (C.stratum_inclusion i) (B₁.stratum_inclusion i) f :=
    tower_limit_pullback f C B₁ L σ₁ hd.zero₁ hd.pullback₁ i hi.le
  exact pullback_surjective_on_range_general hsq x (hd.support_condition_2 i hi x hx)

theorem tower_pair_data.sigma2_surjective_on_support (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₂.blowup_sequence_term i)) (hx : x ∈ (B₂.center i).support) :
    ∃ y : ↥(C.blowup_sequence_term i), (σ₂ i hi.le).base y = x := by
  have hsq : IsPullback (σ₂ i hi.le) (C.stratum_inclusion i) (B₂.stratum_inclusion i) g :=
    tower_limit_pullback g C B₂ L σ₂ hd.zero₂ hd.pullback₂ i hi.le
  exact pullback_surjective_on_range_general hsq x (hd.term_rmdbus i hi x hx)

theorem zero_level_compat (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ hi : (0 : ℕ) ≤ L,
      (a 0).subschemeι ≫ σ₁ 0 hi =
        (a 0).subschemeι ≫ σ₂ 0 hi ≫ (B₁.isoZero ≪≫ B₂.isoZero.symm).inv := by
  intro hi
  have h1 : σ₁ 0 hi ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f := hd.zero₁
  have h2 : σ₂ 0 hi ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g := hd.zero₂
  have h0 := hd.tower_pair_field
  rw [← cancel_mono B₁.isoZero.hom]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id, Category.comp_id]
  rw [h1, h2]
  exact h0

def zero_level_iso (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a) :
    level_iso_compat C B₁ B₂ L σ₁ σ₂ a 0 where
  iso := B₁.isoZero ≪≫ B₂.isoZero.symm
  compat := zero_level_compat hd

theorem zero_level_iso_hom_comp (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a) :
    (zero_level_iso hd).iso.hom ≫ B₂.isoZero.hom = B₁.isoZero.hom := by
  show (B₁.isoZero ≪≫ B₂.isoZero.symm).hom ≫ B₂.isoZero.hom = B₁.isoZero.hom
  simp

theorem level_iso_compat.center_comap_iso (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : level_iso_compat C B₁ B₂ L σ₁ σ₂ a i) :
    (B₂.center i).comap st.iso.hom = B₁.center i := by
  have v_le_bound_expr : ∀ y : ↥(C.blowup_sequence_term i), y ∈ (C.center i).support →
      (σ₁ i hi.le).base y = st.iso.inv.base ((σ₂ i hi.le).base y) := by
    intro y hy
    have hy2 : y ∈ (a i).support := support_anti_mono_ideal_sheaf (hd.center_le_a i hi) y hy
    obtain ⟨z, hz⟩ := support_point_lifts_subscheme (a i) y hy2
    have e1 : ((a i).subschemeι ≫ σ₁ i hi.le).base z
        = ((a i).subschemeι ≫ σ₂ i hi.le ≫ st.iso.inv).base z := by
      rw [st.compat hi.le]
    have e2 : (σ₁ i hi.le).base ((a i).subschemeι.base z)
        = st.iso.inv.base ((σ₂ i hi.le).base ((a i).subschemeι.base z)) := e1
    rw [hz] at e2
    exact e2
  have h1 : (B₁.center i).support ≤ ((B₂.center i).comap st.iso.hom).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.sigma1_surjective_on_support i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.center_comap_eq_4 i hi, Scheme.IdealSheafData.comap_support_iff, hy]
      exact hx
    have hy2 : (σ₂ i hi.le).base y ∈ (B₂.center i).support := by
      have := hyc
      rw [hd.center_compat i hi, Scheme.IdealSheafData.comap_support_iff] at this
      exact this
    rw [Scheme.IdealSheafData.comap_support_iff]
    have hx' : x = st.iso.inv.base ((σ₂ i hi.le).base y) := by
      rw [← hy]
      exact v_le_bound_expr y hyc
    rw [hx', Scheme.inv_hom_apply]
    exact hy2
  have h2 : (B₂.center i).support ≤ ((B₁.center i).comap st.iso.inv).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.sigma2_surjective_on_support i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.center_compat i hi, Scheme.IdealSheafData.comap_support_iff, hy]
      exact hx
    have hy1 : (σ₁ i hi.le).base y ∈ (B₁.center i).support := by
      have := hyc
      rw [hd.center_comap_eq_4 i hi, Scheme.IdealSheafData.comap_support_iff] at this
      exact this
    rw [Scheme.IdealSheafData.comap_support_iff, ← hy, ← v_le_bound_expr y hyc]
    exact hy1
  have padic_val_bound : (B₂.center i).comap st.iso.hom ≤ B₁.center i :=
    hd.lift_consistency i hi _ h1
  have h_card_sum : (B₁.center i).comap st.iso.inv ≤ B₂.center i :=
    hd.ideal_sheaf_lift i hi _ h2
  have h_trdeg_mono : B₁.center i ≤ (B₂.center i).comap st.iso.hom := by
    have hmono : ((B₁.center i).comap st.iso.inv).comap st.iso.hom
        ≤ (B₂.center i).comap st.iso.hom :=
      Scheme.IdealSheafData.comap_mono st.iso.hom h_card_sum
    rwa [← Scheme.IdealSheafData.comap_comp, st.iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at hmono
  exact le_antisymm padic_val_bound h_trdeg_mono

theorem level_iso_compat.exists_iso_at_succ (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : level_iso_compat C B₁ B₂ L σ₁ σ₂ a i) :
    ∃ e : B₁.blowup_sequence_term (i + 1) ≅ B₂.blowup_sequence_term (i + 1),
      e.hom ≫ B₂.blowup_sequence_step i ≫ st.iso.inv = B₁.blowup_sequence_step i := by
  have h2 : normalized_blowup (B₂.blowup_sequence_step i ≫ st.iso.symm.hom)
      ((B₂.center i).comap st.iso.symm.inv) :=
    (hd.h_normalized_blowup_3 i hi).lifting_property_iso_invariance st.iso.symm
  rw [Iso.symm_hom, Iso.symm_inv, level_iso_compat.center_comap_iso hd hi st] at h2
  exact (hd.blowup_sequence_2 i hi).admissible_schemes_isomorphic h2

theorem level_iso_compat.iso_compat_rewrite {i : ℕ} (st : level_iso_compat C B₁ B₂ L σ₁ σ₂ a i)
    (e : B₁.blowup_sequence_term (i + 1) ≅ B₂.blowup_sequence_term (i + 1))
    (he : e.hom ≫ B₂.blowup_sequence_step i ≫ st.iso.inv = B₁.blowup_sequence_step i) :
    e.hom ≫ B₂.blowup_sequence_step i = B₁.blowup_sequence_step i ≫ st.iso.hom := by
  rw [← he]
  simp

def level_iso_compat.choose_step_iso (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : level_iso_compat C B₁ B₂ L σ₁ σ₂ a i) :
    B₁.blowup_sequence_term (i + 1) ≅ B₂.blowup_sequence_term (i + 1) :=
  (level_iso_compat.exists_iso_at_succ hd hi st).choose

theorem level_iso_compat.chosen_iso_compat (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : level_iso_compat C B₁ B₂ L σ₁ σ₂ a i) :
    (level_iso_compat.choose_step_iso hd hi st).hom ≫ B₂.blowup_sequence_step i ≫ st.iso.inv = B₁.blowup_sequence_step i :=
  (level_iso_compat.exists_iso_at_succ hd hi st).choose_spec

theorem level_iso_compat.chosen_iso_subscheme_compat (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : level_iso_compat C B₁ B₂ L σ₁ σ₂ a i) :
    ∀ hj : i + 1 ≤ L,
      (a (i + 1)).subschemeι ≫ σ₁ (i + 1) hj =
        (a (i + 1)).subschemeι ≫ σ₂ (i + 1) hj ≫ (level_iso_compat.choose_step_iso hd hi st).inv := by
  intro hj
  have h_center_eq_comap : C.center i = (B₁.center i).comap (σ₁ i hi.le) := hd.center_comap_eq_4 i hi
  have hinv : (B₁.center i).comap st.iso.inv = B₂.center i := by
    have h := level_iso_compat.center_comap_iso hd hi st
    rw [← h, ideal_sheaf_comap_comap_iso_inv]
  have center_comap_eq_3 : (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) = C.center i := by
    rw [Scheme.IdealSheafData.comap_comp, hinv, ← hd.center_compat i hi]
  have h_diag_decomposition : (B₁.center i).comap (σ₁ i hi.le)
      = (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) := by
    rw [← h_center_eq_comap, center_comap_eq_3]
  have hρ : normalized_blowup (C.blowup_sequence_step i) ((B₁.center i).comap (σ₁ i hi.le)) := by
    rw [← h_center_eq_comap]
    exact hd.normalized_blowup_3 i hi
  have hf' : σ₁ (i + 1) hj ≫ B₁.blowup_sequence_step i = C.blowup_sequence_step i ≫ σ₁ i hi.le :=
    (hd.pullback₁ i hi).w
  have hspec := level_iso_compat.chosen_iso_compat hd hi st
  have exists_lift_with_decomposition : σ₂ (i + 1) hj ≫ B₂.blowup_sequence_step i = C.blowup_sequence_step i ≫ σ₂ i hi.le :=
    (hd.pullback₂ i hi).w
  have hg' : (σ₂ (i + 1) hj ≫ (level_iso_compat.choose_step_iso hd hi st).inv) ≫ B₁.blowup_sequence_step i
      = C.blowup_sequence_step i ≫ σ₂ i hi.le ≫ st.iso.inv := by
    calc (σ₂ (i + 1) hj ≫ (level_iso_compat.choose_step_iso hd hi st).inv) ≫ B₁.blowup_sequence_step i
        = σ₂ (i + 1) hj ≫ (level_iso_compat.choose_step_iso hd hi st).inv ≫ B₁.blowup_sequence_step i := by
          rw [Category.assoc]
      _ = σ₂ (i + 1) hj ≫ B₂.blowup_sequence_step i ≫ st.iso.inv := by
          rw [← hspec]
          simp
      _ = (σ₂ (i + 1) hj ≫ B₂.blowup_sequence_step i) ≫ st.iso.inv := by rw [Category.assoc]
      _ = C.blowup_sequence_step i ≫ σ₂ i hi.le ≫ st.iso.inv := by rw [exists_lift_with_decomposition, Category.assoc]
  have hc : ideal_sheaf_data_comap (C.blowup_sequence_step i) ((B₁.center i).comap (σ₁ i hi.le)) * a (i + 1)
      = (a i).comap (C.blowup_sequence_step i) := by
    rw [← h_center_eq_comap]
    exact hd.tower_index_bound i hi
  exact hd.main_result_122 (B₁.blowup_sequence_term i) (B₁.blowup_sequence_term (i + 1)) (C.blowup_sequence_term i) (C.blowup_sequence_term (i + 1)) (B₁.blowup_sequence_step i)
    (B₁.center i) (hd.blowup_sequence_2 i hi) (σ₁ i hi.le) (σ₂ i hi.le ≫ st.iso.inv) h_diag_decomposition
    (C.blowup_sequence_step i) hρ (σ₁ (i + 1) hj)
    (σ₂ (i + 1) hj ≫ (level_iso_compat.choose_step_iso hd hi st).inv) hf' hg' (a i) (st.compat hi.le)
    (a (i + 1)) hc

def level_iso_compat.computable_succ_computable_function_closure_5 (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : level_iso_compat C B₁ B₂ L σ₁ σ₂ a i) :
    level_iso_compat C B₁ B₂ L σ₁ σ₂ a (i + 1) where
  iso := level_iso_compat.choose_step_iso hd hi st
  compat := level_iso_compat.chosen_iso_subscheme_compat hd hi st

private def forall_steps (hd : tower_pair_data f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ i : ℕ, i ≤ L → level_iso_compat C B₁ B₂ L σ₁ σ₂ a i
  | 0, _ => zero_level_iso hd
  | (i + 1), h =>
      level_iso_compat.computable_succ_computable_function_closure_5 hd (Nat.lt_of_succ_le h) (forall_steps hd i (Nat.le_of_succ_le h))

theorem blowup_sequence.branch_uniqueness (B B' : blowup_sequence P)
    {φ ψ : V ⟶ P} {D : blowup_sequence V}
    (hlift : ideal_sheaf_comap_congruence_prop.{u})
    (h₁ : morphism_respects_complexes φ D B) (h₂ : morphism_respects_complexes ψ D B')
    (submodule_prop : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.stratum_inclusion i).base x ∈ Set.range φ.base)
    (h_extra_42 : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.stratum_inclusion i).base x ∈ Set.range ψ.base)
    (h_det_eq_9 : ∀ i : ℕ, i < B.length → ∀ J : (B.blowup_sequence_term i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (term_bmbiki : ∀ i : ℕ, i < B'.length → ∀ J : (B'.blowup_sequence_term i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.blowup_sequence_term i).IdealSheafData)
    (house_zero_eq_zero_house_function_and_theta_polynomials : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      ideal_sheaf_data_comap (D.blowup_sequence_step i) (D.center i) * b (i + 1) = (b i).comap (D.blowup_sequence_step i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.filtration_isomorphic B' := by
  unfold morphism_respects_complexes at h₁ h₂
  obtain ⟨take_length_eq, s₁, coordinate_satisfies_H, h_is_pullback_3, hc1⟩ := h₁
  obtain ⟨h_drop_len, s₂, hz2, stratification_lift_2, norm_inv_two_complex_le_one⟩ := h₂
  have hd : tower_pair_data φ ψ D B B' D.length s₁ s₂ b :=
    { tower_pair_field := house_zero_eq_zero_house_function_and_theta_polynomials
      blowup_sequence_2 := fun i hi => B.cosimplicial_object_succ_center_commutative i (by rw [← take_length_eq]; exact hi)
      h_normalized_blowup_3 := fun i hi => B'.cosimplicial_object_succ_center_commutative i (by rw [← h_drop_len]; exact hi)
      normalized_blowup_3 := fun i hi => D.cosimplicial_object_succ_center_commutative i hi
      tower_index_bound := hsucc
      center_le_a := hle
      center_comap_eq_4 := fun i hi => hc1 i hi
      center_compat := fun i hi => norm_inv_two_complex_le_one i hi
      support_condition_2 := fun i hi => submodule_prop i (by rw [← take_length_eq]; exact hi)
      term_rmdbus := fun i hi => h_extra_42 i (by rw [← h_drop_len]; exact hi)
      main_result_122 := hlift
      lift_consistency := fun i hi => h_det_eq_9 i (by rw [← take_length_eq]; exact hi)
      ideal_sheaf_lift := fun i hi => term_bmbiki i (by rw [← h_drop_len]; exact hi)
      pullback₁ := h_is_pullback_3
      pullback₂ := stratification_lift_2
      zero₁ := coordinate_satisfies_H
      zero₂ := hz2 }
  unfold blowup_sequence.filtration_isomorphic
  refine ⟨take_length_eq.symm.trans h_drop_len,
    fun i hi => (forall_steps hd i (le_of_le_of_eq hi take_length_eq.symm)).iso, ?_, ?_, ?_⟩
  · exact zero_level_iso_hom_comp hd
  · intro i hi
    have zmod_divide_by_p : i < D.length := by rw [take_length_eq]; exact hi
    exact level_iso_compat.iso_compat_rewrite (forall_steps hd i zmod_divide_by_p.le)
      (level_iso_compat.choose_step_iso hd zmod_divide_by_p (forall_steps hd i zmod_divide_by_p.le))
      (level_iso_compat.chosen_iso_compat hd zmod_divide_by_p (forall_steps hd i zmod_divide_by_p.le))
  · intro i hi
    have zmod_divide_by_p : i < D.length := by rw [take_length_eq]; exact hi
    exact level_iso_compat.center_comap_iso hd zmod_divide_by_p (forall_steps hd i zmod_divide_by_p.le)

end ideal_sheaf_smooth_resolution

end

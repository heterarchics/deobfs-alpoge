import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.cosimplicial_transitions
import Background.single_step_resolution
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace nash_blowing_up_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

instance closed_immersion_instance_nash_blowing_up_tower_2 (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.chain_from_embedding.isoZero.inv) :=
  inferInstance

def coprod_morphism_from_index (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (s : ℕ) :
    ∀ (i : ℕ), s < i → (T.vanishing_subscheme_nash_blowing_up_tower s ⟶ T.partial_sup_colimit i)
  | 0, h => absurd h (Nat.not_lt_zero s)
  | (i + 1), h =>
      if hs : s = i then
        eqToHom (congrArg T.vanishing_subscheme_nash_blowing_up_tower hs) ≫
          (coprod.inr : T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i)
      else
        coprod_morphism_from_index T s i (by omega) ≫
          (coprod.inl : T.partial_sup_colimit i ⟶ T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i)

variable (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)

def telescope_to_zero {a b : ℕ} (h : a ≤ b) : S.tower_subscheme b ⟶ S.tower_subscheme a :=
  Nat.leRec (motive := fun n _ => S.tower_subscheme n ⟶ S.tower_subscheme a)
    (𝟙 (S.tower_subscheme a)) (fun n _ f => S.subscheme_lift n ≫ f) h

@[simp] theorem transition_morphism_refl_is_id (a : ℕ) :
    S.telescope_to_zero (le_refl a) = 𝟙 (S.tower_subscheme a) := by
  exact Nat.leRec_self ..

private theorem transition_morphism_succ_decompose (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.telescope_to_zero h' = T.subscheme_lift b ≫ T.telescope_to_zero h := by
  exact Nat.leRec_succ ..

theorem transition_morphism_commutes_with_embedding {a b : ℕ} (h : a ≤ b) :
    S.telescope_to_zero h ≫ S.tower_subscheme_inclusion a = S.tower_subscheme_inclusion b ≫ S.chain_from_embedding.val_tendsto_inf h := by
  induction b, h using Nat.le_induction with
  | base =>
      have e1 : S.telescope_to_zero (Nat.le_refl a) = 𝟙 (S.tower_subscheme a) := by
        simp [nash_blowing_up_data.telescope_to_zero, Nat.leRec_self]
      have e2 : S.chain_from_embedding.val_tendsto_inf (Nat.le_refl a) = 𝟙 (S.chain_from_embedding.blowup_sequence_term a) := by
        simp [blowup_sequence.cosimplicial_object_transition_compat]
      simp only [e1, e2, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      have e1 : S.telescope_to_zero (Nat.le_succ_of_le hb) = S.subscheme_lift b ≫ S.telescope_to_zero hb :=
        transition_morphism_succ_decompose S hb
      have e2 : S.chain_from_embedding.val_tendsto_inf (Nat.le_succ_of_le hb)
          = S.chain_from_embedding.blowup_sequence_step b ≫ S.chain_from_embedding.val_tendsto_inf hb := by
        rw [blowup_sequence.cosimplicial_object_succ_transition]
        exact (blowup_sequence.cosimplicial_object_transition_compose S.chain_from_embedding hb (Nat.le_succ b)).symm
      have eval_rename_sum_inr_eq_aeval_map : S.subscheme_lift b ≫ S.tower_subscheme_inclusion b
          = S.tower_subscheme_inclusion (b + 1) ≫ S.chain_from_embedding.blowup_sequence_step b := S.subscheme_lift_commutes b
      rw [e1, e2, Category.assoc, ih, ← Category.assoc, eval_rename_sum_inr_eq_aeval_map]
      simp only [Category.assoc]

theorem telescope_to_zero_succ {a b : ℕ} (h : a ≤ b) :
    S.telescope_to_zero (h.trans (Nat.le_succ b)) = S.subscheme_lift b ≫ S.telescope_to_zero h := by
  simp [telescope_to_zero, Nat.leRec_succ, h]

theorem transition_morphism_transitive {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.telescope_to_zero hbc ≫ S.telescope_to_zero hab = S.telescope_to_zero (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.tower_subscheme b ⟶ S.tower_subscheme b => f ≫ S.telescope_to_zero hab)
        (S.transition_morphism_refl_is_id b)).trans (Category.id_comp _)
  | succ n number_field_height_bound_main ih =>
      rw [transition_morphism_succ_decompose S number_field_height_bound_main, transition_morphism_succ_decompose S (hab.trans number_field_height_bound_main),
        Category.assoc, ih]

private theorem initial_coproduct_iso_exists {A B : Scheme.{u}} (hB : IsInitial B) :
    ∃ u : A ≅ A ⨿ B, u.hom = (coprod.inl : A ⟶ A ⨿ B) := by
  refine ⟨⟨(coprod.inl : A ⟶ A ⨿ B), coprod.desc (𝟙 A) (hB.to A),
    coprod.inl_desc (𝟙 A) (hB.to A), ?_⟩, rfl⟩
  refine coprod.hom_ext ?_ (hB.hom_ext _ _)
  calc (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A) ≫ (coprod.inl : A ⟶ A ⨿ B)
      = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A)) ≫
          (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
    _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
        congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) (coprod.inl_desc (𝟙 A) (hB.to A))
    _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
    _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm

private theorem initial_coproduct_iso_factor {A B Z : Scheme.{u}} (hB : IsInitial B)
    (w : A ⨿ B ≅ Z) :
    ∃ e : A ≅ Z, e.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom := by
  obtain ⟨u, hu⟩ := initial_coproduct_iso_exists (A := A) (B := B) hB
  refine ⟨u ≪≫ w, ?_⟩
  show u.hom ≫ w.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom
  exact congrArg (fun t => t ≫ w.hom) hu

private theorem iso_cancel_composition {A B C D E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) (i : D ≅ E) :
    (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom = (f ≫ g) ≫ h := by
  calc (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom
      = f ≫ ((g ≫ (h ≫ i.inv)) ≫ i.hom) := Category.assoc _ _ _
    _ = f ≫ (g ≫ ((h ≫ i.inv) ≫ i.hom)) :=
        congrArg (fun t => f ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ (i.inv ≫ i.hom))) :=
        congrArg (fun t => f ≫ g ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ 𝟙 E)) :=
        congrArg (fun t : E ⟶ E => f ≫ g ≫ h ≫ t) i.inv_hom_id
    _ = f ≫ (g ≫ h) := congrArg (fun t : C ⟶ E => f ≫ g ≫ t) (Category.comp_id h)
    _ = (f ≫ g) ≫ h := (Category.assoc _ _ _).symm

theorem stage_zero_iso_exists :
    ∃ e : S.tower_subscheme 0 ≅ Y, e.hom ≫ S.emb = S.tower_subscheme_inclusion 0 ≫ S.chain_from_embedding.isoZero.hom := by
  obtain ⟨e, he⟩ := initial_coproduct_iso_factor (A := S.tower_subscheme 0)
    (B := S.partial_sup_colimit 0) (Z := Y) initialIsInitial S.base_case_iso_choice
  refine ⟨e, ?_⟩
  calc e.hom ≫ S.emb
      = ((coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom) ≫ S.emb :=
        congrArg (fun t => t ≫ S.emb) he
    _ = ((coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom ≫
          (S.emb ≫ S.chain_from_embedding.isoZero.inv)) ≫ S.chain_from_embedding.isoZero.hom :=
        (iso_cancel_composition (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0)
          S.base_case_iso_choice.hom S.emb S.chain_from_embedding.isoZero).symm
    _ = S.tower_subscheme_inclusion 0 ≫ S.chain_from_embedding.isoZero.hom :=
        congrArg (fun t => t ≫ S.chain_from_embedding.isoZero.hom) S.base_case_commutes

def iso_zero_to_Y : S.tower_subscheme 0 ≅ Y := S.stage_zero_iso_exists.choose

theorem iso_zero_commutes_with_emb :
    S.iso_zero_to_Y.hom ≫ S.emb = S.tower_subscheme_inclusion 0 ≫ S.chain_from_embedding.isoZero.hom :=
  S.stage_zero_iso_exists.choose_spec

theorem iso_zero_inv_commutes :
    S.iso_zero_to_Y.inv ≫ S.tower_subscheme_inclusion 0 = S.emb ≫ S.chain_from_embedding.isoZero.inv := by
  have h : S.iso_zero_to_Y.hom ≫ S.emb = S.tower_subscheme_inclusion 0 ≫ S.chain_from_embedding.isoZero.hom :=
    S.iso_zero_commutes_with_emb
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem coprod_inv_decomposes :
    S.base_case_iso_choice.inv =
      S.iso_zero_to_Y.inv ≫ (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) := by
  have h2 : S.iso_zero_to_Y.hom ≫ (S.emb ≫ S.chain_from_embedding.isoZero.inv) = S.tower_subscheme_inclusion 0 := by
    rw [← Category.assoc, S.iso_zero_commutes_with_emb, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom =
      S.iso_zero_to_Y.hom := by
    refine (cancel_mono (S.emb ≫ S.chain_from_embedding.isoZero.inv)).mp ?_
    rw [Category.assoc, S.base_case_commutes, h2]
  refine (cancel_mono S.base_case_iso_choice.hom).mp ?_
  rw [Iso.inv_hom_id, Category.assoc, h3, Iso.inv_hom_id]

theorem coprod_inl_retracts_to_iso :
    (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom =
      S.iso_zero_to_Y.hom := by
  have h : S.iso_zero_to_Y.hom ≫ S.base_case_iso_choice.inv =
      (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) := by
    rw [S.coprod_inv_decomposes, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def stage_map_to_Y_nash_blowing_up_tower (i : ℕ) : S.tower_subscheme i ⟶ Y :=
  S.telescope_to_zero (Nat.zero_le i) ≫ S.iso_zero_to_Y.hom

theorem stage_map_commutes_with_emb (i : ℕ) :
    S.stage_map_to_Y_nash_blowing_up_tower i ≫ S.emb = S.tower_subscheme_inclusion i ≫ S.chain_from_embedding.stratum_inclusion i := by
  have h1 : S.stage_map_to_Y_nash_blowing_up_tower i = S.telescope_to_zero (Nat.zero_le i) ≫ S.iso_zero_to_Y.hom := rfl
  have h2 : S.chain_from_embedding.stratum_inclusion i
      = S.chain_from_embedding.val_tendsto_inf (Nat.zero_le i) ≫ S.chain_from_embedding.isoZero.hom :=
    blowup_sequence.cosimplicial_object_zeroth_map_formula S.chain_from_embedding i
  rw [h1, Category.assoc, S.iso_zero_commutes_with_emb, ← Category.assoc,
    S.transition_morphism_commutes_with_embedding (Nat.zero_le i), Category.assoc, h2]

theorem stage_map_zero_eq_iso : S.stage_map_to_Y_nash_blowing_up_tower 0 = S.iso_zero_to_Y.hom := by
  have h : S.telescope_to_zero (Nat.zero_le 0) = 𝟙 (S.tower_subscheme 0) := S.transition_morphism_refl_is_id 0
  show S.telescope_to_zero (Nat.zero_le 0) ≫ S.iso_zero_to_Y.hom = S.iso_zero_to_Y.hom
  rw [h, Category.id_comp]

theorem stage_map_succ_recursion (i : ℕ) :
    S.stage_map_to_Y_nash_blowing_up_tower (i + 1) = S.subscheme_lift i ≫ S.stage_map_to_Y_nash_blowing_up_tower i := by
  have h : S.telescope_to_zero (Nat.zero_le (i + 1)) = S.subscheme_lift i ≫ S.telescope_to_zero (Nat.zero_le i) :=
    transition_morphism_succ_decompose S (Nat.zero_le i)
  show S.telescope_to_zero (Nat.zero_le (i + 1)) ≫ S.iso_zero_to_Y.hom
      = S.subscheme_lift i ≫ (S.telescope_to_zero (Nat.zero_le i) ≫ S.iso_zero_to_Y.hom)
  rw [h, Category.assoc]

theorem stage_map_monotone_compat {a b : ℕ} (h : a ≤ b) :
    S.telescope_to_zero h ≫ S.stage_map_to_Y_nash_blowing_up_tower a = S.stage_map_to_Y_nash_blowing_up_tower b := by
  calc S.telescope_to_zero h ≫ S.stage_map_to_Y_nash_blowing_up_tower a
      = (S.telescope_to_zero h ≫ S.telescope_to_zero (Nat.zero_le a)) ≫ S.iso_zero_to_Y.hom :=
        (Category.assoc _ _ _).symm
    _ = S.telescope_to_zero (Nat.zero_le b) ≫ S.iso_zero_to_Y.hom :=
        congrArg (fun t : S.tower_subscheme b ⟶ S.tower_subscheme 0 => t ≫ S.iso_zero_to_Y.hom)
          (S.transition_morphism_transitive (Nat.zero_le a) h)
    _ = S.stage_map_to_Y_nash_blowing_up_tower b := rfl

def coprod_left_inclusion (i : ℕ) : S.partial_sup_colimit i ⟶ S.partial_sup_colimit (i + 1) :=
  (coprod.inl : S.partial_sup_colimit i ⟶ S.partial_sup_colimit i ⨿ S.vanishing_subscheme_nash_blowing_up_tower i)

theorem coprod_left_inclusion_unfold (i : ℕ) :
    S.coprod_left_inclusion i = (coprod.inl : S.partial_sup_colimit i ⟶ S.partial_sup_colimit i ⨿ S.vanishing_subscheme_nash_blowing_up_tower i) :=
  rfl

theorem coprod_left_then_right_commutes (i : ℕ) :
    S.coprod_left_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
        S.cover_map_nash_blowing_up_tower i =
      (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) :=
  S.cover_map_right_inl_commutes i

theorem coprod_left_right_commutes_postcompose (i : ℕ) {T : Scheme.{u}}
    (g : S.tower_step i ⟶ T) :
    S.coprod_left_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
        S.cover_map_nash_blowing_up_tower i ≫ g =
      (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) ≫ g := by
  have h : S.coprod_left_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
      S.cover_map_nash_blowing_up_tower i = (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) :=
    S.coprod_left_then_right_commutes i
  calc S.coprod_left_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
        S.cover_map_nash_blowing_up_tower i ≫ g
      = (S.coprod_left_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
          S.cover_map_nash_blowing_up_tower i) ≫ g := by simp only [Category.assoc]
    _ = (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) ≫ g := by rw [h]

def coprod_right_inclusion (i : ℕ) : S.vanishing_subscheme_nash_blowing_up_tower i ⟶ S.partial_sup_colimit (i + 1) :=
  (coprod.inr : S.vanishing_subscheme_nash_blowing_up_tower i ⟶ S.partial_sup_colimit i ⨿ S.vanishing_subscheme_nash_blowing_up_tower i)

theorem coprod_right_inclusion_unfold (i : ℕ) :
    S.coprod_right_inclusion i = (coprod.inr : S.vanishing_subscheme_nash_blowing_up_tower i ⟶ S.partial_sup_colimit i ⨿ S.vanishing_subscheme_nash_blowing_up_tower i) :=
  rfl

theorem right_inclusion_commutes_with_transition (i : ℕ) :
    S.coprod_right_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
        S.cover_map_nash_blowing_up_tower i =
      S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) :=
  S.cover_map_right_inr_commutes i

theorem right_inclusion_commutes_with_transition_postcomposed (i : ℕ) {T : Scheme.{u}}
    (g : S.tower_step i ⟶ T) :
    S.coprod_right_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
        S.cover_map_nash_blowing_up_tower i ≫ g =
      S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) ≫ g := by
  have h : S.coprod_right_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
      S.cover_map_nash_blowing_up_tower i = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) :=
    S.right_inclusion_commutes_with_transition i
  calc S.coprod_right_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
        S.cover_map_nash_blowing_up_tower i ≫ g
      = (S.coprod_right_inclusion i ≫ (coprod.inr : S.partial_sup_colimit (i + 1) ⟶ S.tower_step (i + 1)) ≫
          S.cover_map_nash_blowing_up_tower i) ≫ g := by simp only [Category.assoc]
    _ = (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) ≫ g := by rw [h]
    _ = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) ≫ g :=
        Category.assoc _ _ _

theorem coproduct_epimality_at_succ (i : ℕ) {T : Scheme.{u}}
    {f g : S.partial_sup_colimit (i + 1) ⟶ T}
    (hl : S.coprod_left_inclusion i ≫ f = S.coprod_left_inclusion i ≫ g)
    (hr : S.coprod_right_inclusion i ≫ f = S.coprod_right_inclusion i ≫ g) : f = g := by
  refine coprod.hom_ext ?_ ?_
  · exact hl
  · exact hr

theorem face_map_decomposition (s i : ℕ) (h : s < i) :
    S.coprod_morphism_from_index s (i + 1) (Nat.lt_succ_of_lt h) = S.coprod_morphism_from_index s i h ≫ S.coprod_left_inclusion i := by
  have kernel_nonzero : ¬ (s = i) := by omega
  exact dif_neg kernel_nonzero

theorem top_face_map_is_inclusion (i : ℕ) :
    S.coprod_morphism_from_index i (i + 1) (Nat.lt_succ_self i) = S.coprod_right_inclusion i := by
  rw [coprod_morphism_from_index]
  simp [coprod_right_inclusion_unfold]

private theorem coproduct_epimality_general (W : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) :
    ∀ (i : ℕ) (Z : Scheme.{u}) (f g : W.partial_sup_colimit i ⟶ Z),
      (∀ s (hs : s < i), W.coprod_morphism_from_index s i hs ≫ f = W.coprod_morphism_from_index s i hs ≫ g) → f = g := by
  intro i
  induction i with
  | zero =>
      intro Z f g _
      have hI : IsInitial (W.partial_sup_colimit 0) := initialIsInitial
      exact hI.hom_ext f g
  | succ i ih =>
      intro Z f g hf
      refine W.coproduct_epimality_at_succ i ?_ ?_
      · refine ih Z (W.coprod_left_inclusion i ≫ f) (W.coprod_left_inclusion i ≫ g) ?_
        intro s hs
        have h := hf s (Nat.lt_succ_of_lt hs)
        rw [W.face_map_decomposition s i hs] at h
        simp only [Category.assoc] at h
        exact h
      · have h := hf i (Nat.lt_succ_self i)
        rw [W.top_face_map_is_inclusion i] at h
        exact h

theorem coproduct_epimality_S (i : ℕ) {T : Scheme.{u}} {f g : S.partial_sup_colimit i ⟶ T}
    (hf : ∀ s (hs : s < i), S.coprod_morphism_from_index s i hs ≫ f = S.coprod_morphism_from_index s i hs ≫ g) : f = g :=
  coproduct_epimality_general S i T f g hf

theorem left_inclusion_commutes_with_transition (i : ℕ) :
    (coprod.inl : S.tower_subscheme (i + 1) ⟶ S.tower_step (i + 1)) ≫ S.cover_map_nash_blowing_up_tower i =
      S.subscheme_lift i ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) :=
  S.tower_map_inl_commutes i

theorem left_inclusion_commutes_with_transition_postcomposed (i : ℕ) {T : Scheme.{u}} (g : S.tower_step i ⟶ T) :
    (coprod.inl : S.tower_subscheme (i + 1) ⟶ S.tower_step (i + 1)) ≫ S.cover_map_nash_blowing_up_tower i ≫ g =
      S.subscheme_lift i ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) ≫ g := by
  rw [← Category.assoc, S.tower_map_inl_commutes i, Category.assoc]

def coproduct_projection {a b : ℕ} (h : a ≤ b) : S.tower_step b ⟶ S.tower_step a :=
  Nat.leRec (motive := fun n _ => S.tower_step n ⟶ S.tower_step a)
    (𝟙 (S.tower_step a)) (fun n _ f => S.cover_map_nash_blowing_up_tower n ≫ f) h

@[simp] theorem coproduct_projection_refl (a : ℕ) :
    S.coproduct_projection (le_refl a) = 𝟙 (S.tower_step a) := by
  exact Nat.leRec_self ..

theorem coproduct_projection_succ_decompose {a b : ℕ} (h : a ≤ b) :
    S.coproduct_projection (h.trans (Nat.le_succ b)) = S.cover_map_nash_blowing_up_tower b ≫ S.coproduct_projection h := by
  simp [coproduct_projection, Nat.leRec_succ, h]

private theorem coproduct_projection_succ_decompose_general (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.coproduct_projection h' = T.cover_map_nash_blowing_up_tower b ≫ T.coproduct_projection h := by
  exact Nat.leRec_succ ..

theorem coproduct_projection_transitive {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.coproduct_projection hbc ≫ S.coproduct_projection hab = S.coproduct_projection (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.tower_step b ⟶ S.tower_step b => f ≫ S.coproduct_projection hab)
        (S.coproduct_projection_refl b)).trans (Category.id_comp _)
  | succ n number_field_height_bound_main ih =>
      rw [coproduct_projection_succ_decompose_general S number_field_height_bound_main, coproduct_projection_succ_decompose_general S (hab.trans number_field_height_bound_main),
        Category.assoc, ih]

theorem left_inclusion_commutes_with_projection {a b : ℕ} (h : a ≤ b) :
    (coprod.inl : S.tower_subscheme b ⟶ S.tower_step b) ≫ S.coproduct_projection h =
      S.telescope_to_zero h ≫ (coprod.inl : S.tower_subscheme a ⟶ S.tower_step a) := by
  induction b, h using Nat.le_induction with
  | base =>
      rw [S.coproduct_projection_refl a, S.transition_morphism_refl_is_id a, Category.comp_id, Category.id_comp]
  | succ b hb ih =>
      rw [coproduct_projection_succ_decompose_general S hb, transition_morphism_succ_decompose S hb,
        ← Category.assoc, S.left_inclusion_commutes_with_transition b, Category.assoc, ih]
      simp only [Category.assoc]

private theorem face_map_commutes_with_projection_via_inclusion (W : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) :
    ∀ (b a s : ℕ) (hab : a ≤ b) (map_4 : a ≤ s) (quadratic_form_bound_by_rank : s < b),
      W.coprod_morphism_from_index s b quadratic_form_bound_by_rank ≫ (coprod.inr : W.partial_sup_colimit b ⟶ W.tower_step b) ≫ W.coproduct_projection hab =
        W.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ W.telescope_to_zero map_4 ≫ (coprod.inl : W.tower_subscheme a ⟶ W.tower_step a) := by
  intro b
  induction b with
  | zero => exact fun a s _ _ quadratic_form_bound_by_rank => absurd quadratic_form_bound_by_rank (Nat.not_lt_zero s)
  | succ b ih =>
      intro a s hab map_4 quadratic_form_bound_by_rank
      by_cases h : s = b
      · subst h
        have hd : W.coproduct_projection hab = W.cover_map_nash_blowing_up_tower s ≫ W.coproduct_projection map_4 := W.coproduct_projection_succ_decompose map_4
        have bilinear_form_sub_left : W.coprod_morphism_from_index s (s + 1) quadratic_form_bound_by_rank = W.coprod_right_inclusion s := W.top_face_map_is_inclusion s
        rw [bilinear_form_sub_left, hd, W.right_inclusion_commutes_with_transition_postcomposed s (W.coproduct_projection map_4),
          W.left_inclusion_commutes_with_projection map_4]
      · have height_ineq_bound : s < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp quadratic_form_bound_by_rank) h
        have hab' : a ≤ b := map_4.trans height_ineq_bound.le
        have hd : W.coproduct_projection hab = W.cover_map_nash_blowing_up_tower b ≫ W.coproduct_projection hab' := W.coproduct_projection_succ_decompose hab'
        have hf : W.coprod_morphism_from_index s (b + 1) quadratic_form_bound_by_rank = W.coprod_morphism_from_index s b height_ineq_bound ≫ W.coprod_left_inclusion b :=
          W.face_map_decomposition s b height_ineq_bound
        rw [hf, hd, Category.assoc,
          W.coprod_left_right_commutes_postcompose b (W.coproduct_projection hab')]
        exact ih a s hab' map_4 height_ineq_bound

theorem commutation_inr_composition {a b s : ℕ} (hab : a ≤ b) (map_4 : a ≤ s) (quadratic_form_bound_by_rank : s < b) :
    S.coprod_morphism_from_index s b quadratic_form_bound_by_rank ≫ (coprod.inr : S.partial_sup_colimit b ⟶ S.tower_step b) ≫ S.coproduct_projection hab =
      S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.telescope_to_zero map_4 ≫ (coprod.inl : S.tower_subscheme a ⟶ S.tower_step a) :=
  face_map_commutes_with_projection_via_inclusion S b a s hab map_4 quadratic_form_bound_by_rank

def transition_morphism_nash_blowing_up_tower {a b : ℕ} (h : a ≤ b) : S.partial_sup_colimit a ⟶ S.partial_sup_colimit b :=
  Nat.leRec (motive := fun n _ => S.partial_sup_colimit a ⟶ S.partial_sup_colimit n)
    (𝟙 (S.partial_sup_colimit a)) (fun n _ f => f ≫ S.coprod_left_inclusion n) h

@[simp] theorem transition_morphism_refl (a : ℕ) :
    S.transition_morphism_nash_blowing_up_tower (le_refl a) = 𝟙 (S.partial_sup_colimit a) := by
  exact Nat.leRec_self ..

theorem transition_morphism_succ {a b : ℕ} (h : a ≤ b) :
    S.transition_morphism_nash_blowing_up_tower (h.trans (Nat.le_succ b)) = S.transition_morphism_nash_blowing_up_tower h ≫ S.coprod_left_inclusion b := by
  exact Nat.leRec_succ ..

private theorem transition_morphism_succ_instance (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.transition_morphism_nash_blowing_up_tower h' = T.transition_morphism_nash_blowing_up_tower h ≫ T.coprod_left_inclusion b := by
  exact Nat.leRec_succ ..

theorem inclusion_composed_with_transition {s a b : ℕ} (hsa : s < a) (hab : a ≤ b) :
    S.coprod_morphism_from_index s a hsa ≫ S.transition_morphism_nash_blowing_up_tower hab = S.coprod_morphism_from_index s b (lt_of_lt_of_le hsa hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
      exact Eq.trans
        (congrArg (fun t : S.partial_sup_colimit a ⟶ S.partial_sup_colimit a => S.coprod_morphism_from_index s a hsa ≫ t)
          (S.transition_morphism_refl a))
        (Category.comp_id _)
  | succ b hb ih =>
      have h1 : S.transition_morphism_nash_blowing_up_tower (Nat.le_succ_of_le hb) = S.transition_morphism_nash_blowing_up_tower hb ≫ S.coprod_left_inclusion b :=
        transition_morphism_succ_instance S hb
      calc S.coprod_morphism_from_index s a hsa ≫ S.transition_morphism_nash_blowing_up_tower (Nat.le_succ_of_le hb)
          = S.coprod_morphism_from_index s a hsa ≫ (S.transition_morphism_nash_blowing_up_tower hb ≫ S.coprod_left_inclusion b) :=
            congrArg
              (fun t : S.partial_sup_colimit a ⟶ S.partial_sup_colimit (b + 1) => S.coprod_morphism_from_index s a hsa ≫ t) h1
        _ = (S.coprod_morphism_from_index s a hsa ≫ S.transition_morphism_nash_blowing_up_tower hb) ≫ S.coprod_left_inclusion b :=
            (Category.assoc _ _ _).symm
        _ = S.coprod_morphism_from_index s b (lt_of_lt_of_le hsa hb) ≫ S.coprod_left_inclusion b :=
            congrArg (fun t : S.vanishing_subscheme_nash_blowing_up_tower s ⟶ S.partial_sup_colimit b => t ≫ S.coprod_left_inclusion b) ih
        _ = S.coprod_morphism_from_index s (b + 1) (lt_of_lt_of_le hsa (Nat.le_succ_of_le hb)) :=
            (S.face_map_decomposition s b (lt_of_lt_of_le hsa hb)).symm

theorem commutation_inr_transition {a b : ℕ} (hab : a ≤ b) :
    S.transition_morphism_nash_blowing_up_tower hab ≫ (coprod.inr : S.partial_sup_colimit b ⟶ S.tower_step b) ≫ S.coproduct_projection hab =
      (coprod.inr : S.partial_sup_colimit a ⟶ S.tower_step a) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [S.transition_morphism_refl a, S.coproduct_projection_refl a, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      rw [transition_morphism_succ_instance S hb, coproduct_projection_succ_decompose_general S hb, Category.assoc,
        S.coprod_left_right_commutes_postcompose b (S.coproduct_projection hb), ih]

theorem bound_on_sequence (i : ℕ) :
    S.ideal_sheaf_comap i ≤ S.kernel_ideal_sheaf i := by
  have h : S.kernel_ideal_sheaf i =
      ((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).map (S.complement_open_set i).ι := rfl
  rw [h]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

private theorem scheme_composition_base_map {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

theorem support_subset_preimage (i : ℕ) :
    ((S.kernel_ideal_sheaf i).support : Set ↥(S.tower_subscheme i)) ⊆
      ⇑(S.tower_subscheme_inclusion i).base ⁻¹' ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
  have h1 : (S.center_ideal_data i).comap (S.tower_subscheme_inclusion i) ≤ S.kernel_ideal_sheaf i :=
    S.bound_on_sequence i
  have h2 : S.center_ideal_data i ≤ (S.kernel_ideal_sheaf i).map (S.tower_subscheme_inclusion i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
  have hu : (S.kernel_ideal_sheaf i).subschemeMap (S.center_ideal_data i) (S.tower_subscheme_inclusion i) h2 ≫
        (S.center_ideal_data i).subschemeι =
      (S.kernel_ideal_sheaf i).subschemeι ≫ S.tower_subscheme_inclusion i :=
    Scheme.IdealSheafData.subschemeMap_subschemeι ..
  intro x hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨z, rfl⟩ := hx
  have key : ⇑((S.kernel_ideal_sheaf i).subschemeMap (S.center_ideal_data i) (S.tower_subscheme_inclusion i) h2 ≫
        (S.center_ideal_data i).subschemeι).base z =
      ⇑((S.kernel_ideal_sheaf i).subschemeι ≫ S.tower_subscheme_inclusion i).base z := by
    rw [hu]
  rw [scheme_composition_base_map, scheme_composition_base_map] at key
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, key⟩

end nash_blowing_up_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

theorem component_zero_eq (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition) (i : ℕ) :
    (S.mk_tower_structure h).blowup_sequence_step i = S.cover_map_nash_blowing_up_tower i := by
  have h1 : (S.mk_tower_structure h).blowup_sequence_step i = (S.mk_tower_structure h).val_tendsto_inf (Nat.le_succ i) :=
    blowup_sequence.cosimplicial_object_succ_transition (S.mk_tower_structure h) i
  have h2 : (S.mk_tower_structure h).val_tendsto_inf (Nat.le_succ i)
      = (S.mk_tower_structure h).is_scalar_tower_map.map (homOfLE (Nat.le_succ i)).op :=
    blowup_sequence.cosimplicial_object_transition_compat (S.mk_tower_structure h) (Nat.le_succ i)
  rw [h1, h2]
  exact S.tower_functor_map i

theorem transition_map_eq (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition) {a b : ℕ}
    (hab : a ≤ b) : (S.mk_tower_structure h).val_tendsto_inf hab = S.coproduct_projection hab := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h1 : (S.mk_tower_structure h).val_tendsto_inf (Nat.le_refl a) = 𝟙 ((S.mk_tower_structure h).is_scalar_tower_map.obj (op a)) :=
        (blowup_sequence.cosimplicial_object_transition_compat (S.mk_tower_structure h) (Nat.le_refl a)).trans
          ((S.mk_tower_structure h).is_scalar_tower_map.map_id (op a))
      exact h1.trans (S.coproduct_projection_refl a).symm
  | succ b hb ih =>
      have e1 : (S.mk_tower_structure h).val_tendsto_inf (hb.trans (Nat.le_succ b))
          = (S.mk_tower_structure h).val_tendsto_inf (Nat.le_succ b) ≫ (S.mk_tower_structure h).val_tendsto_inf hb :=
        (blowup_sequence.cosimplicial_object_transition_compose (S.mk_tower_structure h) hb (Nat.le_succ b)).symm
      have e2 : (S.mk_tower_structure h).val_tendsto_inf (Nat.le_succ b) = S.cover_map_nash_blowing_up_tower b :=
        (blowup_sequence.cosimplicial_object_succ_transition (S.mk_tower_structure h) b).symm.trans (component_zero_eq S h b)
      have eval_rename_sum_inr_eq_aeval_map : S.coproduct_projection (hb.trans (Nat.le_succ b)) = S.cover_map_nash_blowing_up_tower b ≫ S.coproduct_projection hb :=
        S.coproduct_projection_succ_decompose hb
      have bounded_rational_projection_with_lifting_main_implication_chains : (S.mk_tower_structure h).val_tendsto_inf (Nat.le_succ b) ≫ (S.mk_tower_structure h).val_tendsto_inf hb
          = S.cover_map_nash_blowing_up_tower b ≫ S.coproduct_projection hb := by
        rw [e2, ih]
        exact rfl
      exact (e1.trans bounded_rational_projection_with_lifting_main_implication_chains).trans eval_rename_sum_inr_eq_aeval_map.symm

theorem commutation_inr_with_projection (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition)
    (s i : ℕ) (hs : s < i) :
    S.coprod_morphism_from_index s i hs ≫ (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) ≫
        (S.mk_tower_structure h).stratum_inclusion i =
      S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.stage_map_to_Y_nash_blowing_up_tower s := by
  have h_equiv : (S.mk_tower_structure h).val_tendsto_inf (Nat.zero_le i) = S.coproduct_projection (Nat.zero_le i) :=
    transition_map_eq S h (Nat.zero_le i)
  have forall_index_leq : (S.mk_tower_structure h).stratum_inclusion i
      = S.coproduct_projection (Nat.zero_le i) ≫ S.base_case_iso_choice.hom :=
    Eq.trans (blowup_sequence.cosimplicial_object_zeroth_map_formula (S.mk_tower_structure h) i)
      (congrArg (fun t : S.tower_step i ⟶ S.tower_step 0 => t ≫ S.base_case_iso_choice.hom) h_equiv)
  have v_le_bound_expr := S.commutation_inr_composition (Nat.zero_le i) (Nat.zero_le s) hs
  calc S.coprod_morphism_from_index s i hs ≫ (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) ≫
        (S.mk_tower_structure h).stratum_inclusion i
      = (S.coprod_morphism_from_index s i hs ≫ (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) ≫
          S.coproduct_projection (Nat.zero_le i)) ≫ S.base_case_iso_choice.hom := by
        rw [forall_index_leq]; simp only [Category.assoc]
    _ = (S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.telescope_to_zero (Nat.zero_le s) ≫
          (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0)) ≫ S.base_case_iso_choice.hom := by
        rw [v_le_bound_expr]
    _ = S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.telescope_to_zero (Nat.zero_le s) ≫
          ((coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom) := by
        simp only [Category.assoc]
    _ = S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.telescope_to_zero (Nat.zero_le s) ≫ S.iso_zero_to_Y.hom := by
        rw [S.coprod_inl_retracts_to_iso]
    _ = S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.stage_map_to_Y_nash_blowing_up_tower s := rfl

theorem commutation_inl_with_projection (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition) (i : ℕ) :
    (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) ≫ (S.mk_tower_structure h).stratum_inclusion i =
      S.stage_map_to_Y_nash_blowing_up_tower i := by
  have h_equiv : (S.mk_tower_structure h).val_tendsto_inf (Nat.zero_le i) = S.coproduct_projection (Nat.zero_le i) :=
    transition_map_eq S h (Nat.zero_le i)
  have forall_index_leq : (S.mk_tower_structure h).stratum_inclusion i
      = S.coproduct_projection (Nat.zero_le i) ≫ S.base_case_iso_choice.hom :=
    Eq.trans (blowup_sequence.cosimplicial_object_zeroth_map_formula (S.mk_tower_structure h) i)
      (congrArg (fun t : S.tower_step i ⟶ S.tower_step 0 => t ≫ S.base_case_iso_choice.hom) h_equiv)
  calc (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) ≫ (S.mk_tower_structure h).stratum_inclusion i
      = ((coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) ≫ S.coproduct_projection (Nat.zero_le i)) ≫
          S.base_case_iso_choice.hom := by
        rw [forall_index_leq]; simp only [Category.assoc]
    _ = (S.telescope_to_zero (Nat.zero_le i) ≫ (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0)) ≫
          S.base_case_iso_choice.hom := by
        rw [S.left_inclusion_commutes_with_projection (Nat.zero_le i)]
    _ = S.telescope_to_zero (Nat.zero_le i) ≫
          ((coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom) :=
        Category.assoc _ _ _
    _ = S.telescope_to_zero (Nat.zero_le i) ≫ S.iso_zero_to_Y.hom := by
        rw [S.coprod_inl_retracts_to_iso]
    _ = S.stage_map_to_Y_nash_blowing_up_tower i := rfl

end ideal_sheaf_smooth_resolution

end

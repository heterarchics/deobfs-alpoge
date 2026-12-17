import Mathlib
import Background.ideal_sheaf_lifting
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_comap_map
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.transition_morphism_tower
import Background.affine_embedding_tower

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def ideal_sheaf_eq_implies_subscheme_iso {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)

@[reassoc (attr := simp)]
theorem subscheme_iso_compat_with_inclusion {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (ideal_sheaf_eq_implies_subscheme_iso h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp [ideal_sheaf_eq_implies_subscheme_iso]

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

structure tower_morphism_structure (S S' : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) where
  ambient_map : S.ambient_affine_space ⟶ S'.ambient_affine_space
  is_closed_immersion_7 : AlgebraicGeometry.IsClosedImmersion ambient_map
  emb_commute : S.emb ≫ ambient_map = S'.emb
  rank_eq_witness_rank : S.edge_length = S'.edge_length
  scaled_period_map : ∀ i : ℕ, i ≤ S'.edge_length → (S.step_three i ⟶ S'.step_three i)
  tower_morphism_3 :
    ∀ (i : ℕ) (hi : i ≤ S'.edge_length), AlgebraicGeometry.IsClosedImmersion (scaled_period_map i hi)
  tower_morphism :
    scaled_period_map 0 (Nat.zero_le _) ≫ S'.chain_from_embedding.isoZero.hom =
      S.chain_from_embedding.isoZero.hom ≫ ambient_map
  tower_morphism_field :
    ∀ (i : ℕ) (hi : i < S'.edge_length),
      scaled_period_map (i + 1) hi ≫ S'.tower_map_nash_blowing_up_tower i = S.tower_map_nash_blowing_up_tower i ≫ scaled_period_map i hi.le
  field_name :
    ∀ (i : ℕ) (hi : i < S'.edge_length),
      S'.center_ideal_data i = pushforward_ideal (scaled_period_map i hi.le) (S.center_ideal_data i)
  tower_morphism_2 :
    ∀ (i : ℕ) (hi : i < S'.edge_length),
      (scaled_period_map (i + 1) hi).ker =
        ideal_sheaf_data_ker_of_morphism (S'.tower_map_nash_blowing_up_tower i) (S'.center_ideal_data i) (scaled_period_map i hi.le).ker

namespace tower_morphism_structure

section Basic

variable {S S' : nash_blowing_up_data k Y indexed_family_pullback_along_sigma}

instance closed_immersion_of_morphism_data (P : tower_morphism_structure S S') :
    AlgebraicGeometry.IsClosedImmersion P.ambient_map :=
  P.is_closed_immersion_7

instance stage_closed_immersion (P : tower_morphism_structure S S') (i : ℕ) (hi : i ≤ S'.edge_length) :
    AlgebraicGeometry.IsClosedImmersion (P.scaled_period_map i hi) :=
  P.tower_morphism_3 i hi

theorem stage_index_bound (P : tower_morphism_structure S S') {i : ℕ} (hi : i ≤ S'.edge_length) : i ≤ S.edge_length :=
  hi.trans_eq P.rank_eq_witness_rank.symm

end Basic

section section_name_72

variable (S S' : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (f : S.ambient_affine_space ⟶ S'.ambient_affine_space)
  [AlgebraicGeometry.IsClosedImmersion f]

private theorem choose_stage_is_closed_immersion
    (h : filtration_descends_along_closed_immersion f S.chain_from_embedding S'.chain_from_embedding) (i : ℕ) (hi : i ≤ S'.edge_length) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)

private theorem choose_zero_commutes_iso_zero
    (h : filtration_descends_along_closed_immersion f S.chain_from_embedding S'.chain_from_embedding) :
    h.2.choose 0 ((Nat.zero_le S'.edge_length).trans_eq h.1.symm) ≫ S'.chain_from_embedding.isoZero.hom =
      S.chain_from_embedding.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1

private theorem choose_succ_compatibility
    (h : filtration_descends_along_closed_immersion f S.chain_from_embedding S'.chain_from_embedding) (i : ℕ) (hi : i < S'.edge_length) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.tower_map_nash_blowing_up_tower i =
      S.tower_map_nash_blowing_up_tower i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)

private theorem choose_section_compatibility
    (h : filtration_descends_along_closed_immersion f S.chain_from_embedding S'.chain_from_embedding) (i : ℕ) (hi : i < S'.edge_length) :
    S'.center_ideal_data i =
      pushforward_ideal (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.center_ideal_data i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)

private theorem choose_kernel_compatibility
    (h : filtration_descends_along_closed_immersion f S.chain_from_embedding S'.chain_from_embedding) (i : ℕ) (hi : i < S'.edge_length) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      ideal_sheaf_data_ker_of_morphism (S'.tower_map_nash_blowing_up_tower i) (S'.center_ideal_data i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)

def mk_closed_immersion_morphism_data (h_next_component : S.emb ≫ f = S'.emb)
    (h : filtration_descends_along_closed_immersion f S.chain_from_embedding S'.chain_from_embedding) : tower_morphism_structure S S' where
  ambient_map := f
  is_closed_immersion_7 := inferInstance
  emb_commute := h_next_component
  rank_eq_witness_rank := h.1
  scaled_period_map := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  tower_morphism_3 := fun i hi => choose_stage_is_closed_immersion S S' f h i hi
  tower_morphism := choose_zero_commutes_iso_zero S S' f h
  tower_morphism_field := fun i hi => choose_succ_compatibility S S' f h i hi
  field_name := fun i hi => choose_section_compatibility S S' f h i hi
  tower_morphism_2 := fun i hi => choose_kernel_compatibility S S' f h i hi

theorem mk_closed_immersion_morphism_data_morphism_eq (h_next_component : S.emb ≫ f = S'.emb)
    (h : filtration_descends_along_closed_immersion f S.chain_from_embedding S'.chain_from_embedding) :
    (mk_closed_immersion_morphism_data S S' f h_next_component h).ambient_map = f := rfl

end section_name_72

section nonvanishing_on_chart

variable {S S' : nash_blowing_up_data k Y indexed_family_pullback_along_sigma}

private theorem stage_module_map_preserved {T T' : nash_blowing_up_data k Y indexed_family_pullback_along_sigma}
    (P : tower_morphism_structure T T') (i : ℕ) :
    ∀ hi : i ≤ T'.edge_length, (T.tower_ideal_seq i).map (P.scaled_period_map i hi) = T'.tower_ideal_seq i := by
  induction i with
  | zero =>
    intro hi
    have key : T.chain_from_embedding.isoZero.inv ≫ P.scaled_period_map 0 hi
        = P.ambient_map ≫ T'.chain_from_embedding.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.tower_morphism, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.chain_from_embedding.isoZero.inv) ≫ P.scaled_period_map 0 hi
        = T'.emb ≫ T'.chain_from_embedding.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.emb_commute]
    rw [nash_blowing_up_data.tower_ideal_seq_zero, nash_blowing_up_data.tower_ideal_seq_zero, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.edge_length := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.step_three (n + 1)) :=
      T.noetherian_at_index (n + 1) (P.stage_index_bound hi)
    have : AlgebraicGeometry.IsNoetherian (T'.step_three (n + 1)) :=
      T'.noetherian_at_index (n + 1) hi
    have hsq : P.scaled_period_map (n + 1) hi ≫ T'.tower_map_nash_blowing_up_tower n = T.tower_map_nash_blowing_up_tower n ≫ P.scaled_period_map n hn.le :=
      P.tower_morphism_field n hn
    have cover_by_balls : (T.center_ideal_data n).map (P.scaled_period_map n hn.le) = T'.center_ideal_data n := by
      rw [map_eq_ker_compose, P.field_name n hn, pushforward_ideal_unfold]
    have existence_of_differentiable_determinant_function : Scheme.Hom.ker (P.scaled_period_map (n + 1) hi)
        = ideal_sheaf_data_ker_of_morphism (T'.tower_map_nash_blowing_up_tower n) ((T.center_ideal_data n).map (P.scaled_period_map n hn.le))
            (Scheme.Hom.ker (P.scaled_period_map n hn.le)) := by
      rw [cover_by_balls]
      exact P.tower_morphism_2 n hn
    have log_bound := fiber_ideal_map_compat (P.scaled_period_map n hn.le)
      (T.center_ideal_data n) (T.tower_ideal_seq n) (T.tower_map_nash_blowing_up_tower n) (T'.tower_map_nash_blowing_up_tower n)
      (P.scaled_period_map (n + 1) hi) hsq existence_of_differentiable_determinant_function
    rw [nash_blowing_up_data.tower_ideal_seq_succ, nash_blowing_up_data.tower_ideal_seq_succ, log_bound, ih hn.le, cover_by_balls]

theorem stage_iso_exists (P : tower_morphism_structure S S') (i : ℕ) (hi : i ≤ S'.edge_length) :
    ∃ e : S.tower_subscheme i ≅ S'.tower_subscheme i,
      e.hom ≫ S'.tower_subscheme_inclusion i = S.tower_subscheme_inclusion i ≫ P.scaled_period_map i hi := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := stage_module_map_preserved P i hi
  have hA : Scheme.Hom.ker (S.tower_subscheme_inclusion i) = S.tower_ideal_seq i := by
    rw [S.subscheme_from_ideal_sheaf]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.tower_subscheme_inclusion i) = S'.tower_ideal_seq i := by
    rw [S'.subscheme_from_ideal_sheaf]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.tower_subscheme_inclusion i ≫ P.scaled_period_map i hi) := inferInstance
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker (S'.tower_subscheme_inclusion i) = Scheme.Hom.ker (S.tower_subscheme_inclusion i ≫ P.scaled_period_map i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.tower_subscheme_inclusion i)
    (S.tower_subscheme_inclusion i ≫ P.scaled_period_map i hi) existence_of_differentiable_determinant_function
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.tower_subscheme_inclusion i)
    (S.tower_subscheme_inclusion i ≫ P.scaled_period_map i hi) (le_of_eq existence_of_differentiable_determinant_function)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]

def stage_iso (P : tower_morphism_structure S S') (i : ℕ) (hi : i ≤ S'.edge_length) :
    S.tower_subscheme i ≅ S'.tower_subscheme i :=
  (P.stage_iso_exists i hi).choose

@[reassoc (attr := simp)]
theorem stage_iso_commutes (P : tower_morphism_structure S S') (i : ℕ) (hi : i ≤ S'.edge_length) :
    (P.stage_iso i hi).hom ≫ S'.tower_subscheme_inclusion i = S.tower_subscheme_inclusion i ≫ P.scaled_period_map i hi :=
  (P.stage_iso_exists i hi).choose_spec

@[reassoc]
theorem stage_iso_succ_compatibility (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    (P.stage_iso (i + 1) hi).hom ≫ S'.subscheme_lift i =
      S.subscheme_lift i ≫ (P.stage_iso i hi.le).hom := by
  have hmono : Mono (S'.tower_subscheme_inclusion i) := by
    rw [nash_blowing_up_data.subscheme_from_ideal_sheaf]
    infer_instance
  rw [← cancel_mono (S'.tower_subscheme_inclusion i)]
  simp only [Category.assoc]
  rw [stage_iso_commutes P i hi.le, nash_blowing_up_data.subscheme_lift_commutes S' i, ← Category.assoc,
    stage_iso_commutes P (i + 1) hi, Category.assoc, P.tower_morphism_field i hi,
    ← Category.assoc, ← nash_blowing_up_data.subscheme_lift_commutes S i, Category.assoc]

theorem stage_iso_zero_compatibility (P : tower_morphism_structure S S') :
    (P.stage_iso 0 (Nat.zero_le _)).hom ≫ S'.iso_zero_to_Y.hom = S.iso_zero_to_Y.hom := by
  have key : ((P.stage_iso 0 (Nat.zero_le _)).hom ≫ S'.iso_zero_to_Y.hom) ≫ S'.emb
      = S.iso_zero_to_Y.hom ≫ S'.emb := by
    calc ((P.stage_iso 0 (Nat.zero_le _)).hom ≫ S'.iso_zero_to_Y.hom) ≫ S'.emb
        = (P.stage_iso 0 (Nat.zero_le _)).hom ≫ (S'.iso_zero_to_Y.hom ≫ S'.emb) := by
          rw [Category.assoc]
      _ = (P.stage_iso 0 (Nat.zero_le _)).hom ≫ (S'.tower_subscheme_inclusion 0 ≫ S'.chain_from_embedding.isoZero.hom) := by
          rw [S'.iso_zero_commutes_with_emb]
      _ = ((P.stage_iso 0 (Nat.zero_le _)).hom ≫ S'.tower_subscheme_inclusion 0) ≫ S'.chain_from_embedding.isoZero.hom := by
          rw [Category.assoc]
      _ = (S.tower_subscheme_inclusion 0 ≫ P.scaled_period_map 0 (Nat.zero_le _)) ≫ S'.chain_from_embedding.isoZero.hom := by
          rw [P.stage_iso_commutes 0 (Nat.zero_le _)]
      _ = S.tower_subscheme_inclusion 0 ≫ (P.scaled_period_map 0 (Nat.zero_le _) ≫ S'.chain_from_embedding.isoZero.hom) := by
          rw [Category.assoc]
      _ = S.tower_subscheme_inclusion 0 ≫ (S.chain_from_embedding.isoZero.hom ≫ P.ambient_map) := by
          rw [P.tower_morphism]
      _ = (S.tower_subscheme_inclusion 0 ≫ S.chain_from_embedding.isoZero.hom) ≫ P.ambient_map := by
          rw [Category.assoc]
      _ = (S.iso_zero_to_Y.hom ≫ S.emb) ≫ P.ambient_map := by
          rw [S.iso_zero_commutes_with_emb]
      _ = S.iso_zero_to_Y.hom ≫ (S.emb ≫ P.ambient_map) := by
          rw [Category.assoc]
      _ = S.iso_zero_to_Y.hom ≫ S'.emb := by
          rw [P.emb_commute]
  exact (cancel_mono S'.emb).mp key

private theorem closed_immersion_range_subset_of_kernel_le {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx

private theorem closed_immersion_support_eq_range {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (closed_immersion_range_subset_of_kernel_le _ h (le_of_eq existence_of_differentiable_determinant_function.symm))
    (closed_immersion_range_subset_of_kernel_le h _ (le_of_eq existence_of_differentiable_determinant_function))

theorem support_image_under_morphism (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    ((S'.center_ideal_data i).support : Set ↥(S'.step_three i)) =
      ⇑(P.scaled_period_map i hi.le) '' ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
  have left_kernel_of_one_minus_eps := P.field_name i hi
  rw [pushforward_ideal_unfold] at left_kernel_of_one_minus_eps
  have hI : ((S.center_ideal_data i).support : Set ↥(S.step_three i))
      = Set.range ⇑((S.center_ideal_data i).subschemeι) := by
    have h2 := closed_immersion_support_eq_range ((S.center_ideal_data i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.center_ideal_data i).subschemeι ≫ P.scaled_period_map i hi.le)
      = ⇑(P.scaled_period_map i hi.le) ∘ ⇑((S.center_ideal_data i).subschemeι) := rfl
  rw [left_kernel_of_one_minus_eps, closed_immersion_support_eq_range, hI, hcomp, Set.range_comp]

end nonvanishing_on_chart

end tower_morphism_structure

end ideal_sheaf_smooth_resolution

end

import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_conditions
import Background.ideal_sheaf_conditions_2
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def closed_immersion_ker_isomorphic_to_source {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] : (Scheme.Hom.ker f).subscheme ≅ X :=
  (asIso (Scheme.Hom.toImage f)).symm

theorem closed_immersion_ker_iso_composed_with_f {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (closed_immersion_ker_isomorphic_to_source f).hom ≫ f = (Scheme.Hom.ker f).subschemeι := by
  have key := IsIso.inv_hom_id_assoc (Scheme.Hom.toImage f) (Scheme.Hom.imageι f)
  rw [Scheme.Hom.toImage_imageι] at key
  exact key

theorem closed_immersion_ker_iso_inverse_composed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (closed_immersion_ker_isomorphic_to_source f).inv ≫ (Scheme.Hom.ker f).subschemeι = f := by
  rw [← closed_immersion_ker_iso_composed_with_f f, Iso.inv_hom_id_assoc]

namespace torsion_data

def pullback_structure (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) : torsion_data.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  stratum_inclusion := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map (fun D => D.comap h)

@[simp] theorem pullback_base_field_torsion_data_pullback_tower_3 (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_structure Y q h).base = T.base := rfl

@[simp] theorem pullback_scheme_torsion_data_pullback_tower_3 (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_structure Y q h).scheme = Y := rfl

@[simp] theorem pullback_multiplicity (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_structure Y q h).mult = T.mult := rfl

theorem pullback_map_to_spec (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_structure Y q h).stratum_inclusion = q := rfl

theorem pullback_ideal_2 (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_structure Y q h).ideal = T.ideal.comap h := rfl

theorem pullback_boundary (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_structure Y q h).boundary = T.boundary.map (fun D => D.comap h) := rfl

def base_change_along_field_ext (T : torsion_data.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    torsion_data.{u} where
  base := L
  scheme := pullback T.stratum_inclusion (spec_map_of_field_hom T.base L f)
  stratum_inclusion := pullback.snd T.stratum_inclusion (spec_map_of_field_hom T.base L f)
  ideal := T.ideal.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
  mult := T.mult
  boundary :=
    T.boundary.map (fun D => D.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))

@[simp] theorem base_change_base_eq (T : torsion_data.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.base_change_along_field_ext L f).base = L := rfl

@[simp] theorem base_change_mult_eq (T : torsion_data.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.base_change_along_field_ext L f).mult = T.mult := rfl

theorem base_change_scheme_eq (T : torsion_data.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.base_change_along_field_ext L f).scheme = pullback T.stratum_inclusion (spec_map_of_field_hom T.base L f) := rfl

theorem base_change_morphism_eq (T : torsion_data.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.base_change_along_field_ext L f).stratum_inclusion = pullback.snd T.stratum_inclusion (spec_map_of_field_hom T.base L f) := rfl

theorem base_change_ideal_eq (T : torsion_data.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.base_change_along_field_ext L f).ideal =
      T.ideal.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) := rfl

theorem base_change_boundary_eq (T : torsion_data.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.base_change_along_field_ext L f).boundary =
      T.boundary.map
        (fun D => D.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))) := rfl

def subst (T : torsion_data.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (J : Y.IdealSheafData) (E : List Y.IdealSheafData) : torsion_data.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  stratum_inclusion := q
  ideal := J
  mult := T.mult
  boundary := E

@[simp] theorem subst_base_eq (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).base = T.base := rfl

@[simp] theorem subst_scheme_eq (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).scheme = Y := rfl

@[simp] theorem subst_mult_eq (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).mult = T.mult := rfl

theorem subst_morphism_eq (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).stratum_inclusion = q := rfl

theorem subst_ideal_eq (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).ideal = J := rfl

theorem subst_boundary_eq (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).boundary = E := rfl

def set_boundary (T : torsion_data.{u}) (E : List T.scheme.IdealSheafData) :
    torsion_data.{u} where
  base := T.base
  instField := T.instField
  scheme := T.scheme
  stratum_inclusion := T.stratum_inclusion
  ideal := T.ideal
  mult := T.mult
  boundary := E

@[simp] theorem set_boundary_base_eq (T : torsion_data.{u}) (E : List T.scheme.IdealSheafData) :
    (T.set_boundary E).base = T.base := rfl

@[simp] theorem extend_scheme_eq (T : torsion_data.{u}) (E : List T.scheme.IdealSheafData) :
    (T.set_boundary E).scheme = T.scheme := rfl

@[simp] theorem extend_eq_torsion_data_pullback_tower (T : torsion_data.{u})
    (E : List T.scheme.IdealSheafData) : (T.set_boundary E).stratum_inclusion = T.stratum_inclusion := rfl

@[simp] theorem extend_ideal_eq (T : torsion_data.{u}) (E : List T.scheme.IdealSheafData) :
    (T.set_boundary E).ideal = T.ideal := rfl

@[simp] theorem extend_mult_eq (T : torsion_data.{u}) (E : List T.scheme.IdealSheafData) :
    (T.set_boundary E).mult = T.mult := rfl

@[simp] theorem extend_boundary_eq (T : torsion_data.{u})
    (E : List T.scheme.IdealSheafData) : (T.set_boundary E).boundary = E := rfl

@[simp] theorem extend_dim_eq (T : torsion_data.{u}) (E : List T.scheme.IdealSheafData) :
    (T.set_boundary E).dim = T.dim := rfl

@[simp] theorem extend_roundtrip_id (T : torsion_data.{u}) :
    T.set_boundary T.boundary = T := rfl

def filter_non_top {X : Scheme.{u}} (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => !(@decide (D = ⊤) (Classical.propDecidable _)))

def equivalent_non_top {X : Scheme.{u}} (E E' : List X.IdealSheafData) : Prop :=
  filter_non_top E = filter_non_top E'

theorem equivalent_non_top_iff {X : Scheme.{u}} (E E' : List X.IdealSheafData) :
    equivalent_non_top E E' ↔ filter_non_top E = filter_non_top E' := Iff.rfl

theorem equivalent_non_top.Le_refl {X : Scheme.{u}} (E : List X.IdealSheafData) :
    equivalent_non_top E E := rfl

theorem equivalent_non_top.symm {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : equivalent_non_top E E') : equivalent_non_top E' E := Eq.symm h

theorem equivalent_non_top.trans {X : Scheme.{u}} {E E' E'' : List X.IdealSheafData}
    (h : equivalent_non_top E E') (h' : equivalent_non_top E' E'') : equivalent_non_top E E'' := Eq.trans h h'

theorem filter_non_top_append {X : Scheme.{u}} (A B : List X.IdealSheafData) :
    filter_non_top (A ++ B) = filter_non_top A ++ filter_non_top B := by
  simp [filter_non_top, List.filter_append]

theorem equivalent_non_top.equivalent_non_top_append {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : List X.IdealSheafData}
    (h₁ : equivalent_non_top L₁ L₁') (h₂ : equivalent_non_top L₂ L₂') :
    equivalent_non_top (L₁ ++ L₂) (L₁' ++ L₂') := by
  have e₁ : filter_non_top L₁ = filter_non_top L₁' := h₁
  have e₂ : filter_non_top L₂ = filter_non_top L₂' := h₂
  show filter_non_top (L₁ ++ L₂) = filter_non_top (L₁' ++ L₂')
  rw [filter_non_top_append, filter_non_top_append, e₁, e₂]

private theorem filter_non_top_map_commute {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (L : List X.IdealSheafData) :
    filter_non_top ((filter_non_top L).map f) = filter_non_top (L.map f) := by
  have h_ideal_eq_top_2 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, a = ⊤ →
      ∀ M : List Z.IdealSheafData, filter_non_top (a :: M) = filter_non_top M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = true := by simp [ha]
    simp [filter_non_top, hb]
  have h_not_top : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, ¬ a = ⊤ →
      ∀ M : List Z.IdealSheafData, filter_non_top (a :: M) = a :: filter_non_top M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = false := by simp [ha]
    simp [filter_non_top, hb]
  induction L with
  | nil => simp [filter_non_top]
  | cons a L ih =>
    by_cases ha : a = ⊤
    · have bilinear_form_add_left_pointwise_product_bilinear_shift : f a = ⊤ := by rw [ha]; exact hf
      rw [h_ideal_eq_top_2 ha L, List.map_cons, h_ideal_eq_top_2 bilinear_form_add_left_pointwise_product_bilinear_shift (L.map f), ih]
    · by_cases bilinear_form_add_left_pointwise_product_bilinear_shift : f a = ⊤
      · rw [h_not_top ha L, List.map_cons, List.map_cons,
          h_ideal_eq_top_2 bilinear_form_add_left_pointwise_product_bilinear_shift ((filter_non_top L).map f), h_ideal_eq_top_2 bilinear_form_add_left_pointwise_product_bilinear_shift (L.map f), ih]
      · rw [h_not_top ha L, List.map_cons, List.map_cons,
          h_not_top bilinear_form_add_left_pointwise_product_bilinear_shift ((filter_non_top L).map f), h_not_top bilinear_form_add_left_pointwise_product_bilinear_shift (L.map f), ih]

theorem equivalent_non_top.map {X Y : Scheme.{u}} (f : X.IdealSheafData → Y.IdealSheafData)
    (hf : f ⊤ = ⊤) {L L' : List X.IdealSheafData} (h : equivalent_non_top L L') :
    equivalent_non_top (L.map f) (L'.map f) := by
  have e : filter_non_top L = filter_non_top L' := h
  show filter_non_top (L.map f) = filter_non_top (L'.map f)
  rw [← filter_non_top_map_commute f hf L, ← filter_non_top_map_commute f hf L', e]

def boundary_preservation_prop : Prop :=
  ∀ (T : torsion_data.{u}) (E' : List T.scheme.IdealSheafData), T.good_hypotheses →
    equivalent_non_top T.boundary E' → (T.set_boundary E').good_hypotheses

def multiplicity_bound_torsion_data_pullback_tower (T : torsion_data.{u}) : Prop :=
  ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)

theorem multiplicity_bound_iff (T : torsion_data.{u}) :
    T.multiplicity_bound_torsion_data_pullback_tower ↔ ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞) := Iff.rfl

def finite_type_multiplicity_condition (T : torsion_data.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion) : Prop :=
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := hft
  haveI : IsNoetherianRing T.base := inferInstance
  ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult

end torsion_data

namespace tower_with_ideal_data

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def boundary_support_union (s : tower_with_ideal_data p I m E) (t : ℕ) : Set ↥(s.toblowup_sequence.blowup_sequence_term t) :=
  ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toblowup_sequence.blowup_sequence_term t)))

theorem mem_boundary_support_iff (s : tower_with_ideal_data p I m E) (t : ℕ)
    (x : ↥(s.toblowup_sequence.blowup_sequence_term t)) :
    x ∈ s.boundary_support_union t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) := hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) :=
      Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
    exact hx'

theorem mem_boundary_support_iff_fin (s : tower_with_ideal_data p I m E) (t : ℕ)
    (x : ↥(s.toblowup_sequence.blowup_sequence_term t)) :
    x ∈ s.boundary_support_union t ↔
      ∃ i : Fin (s.boundary t).length,
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t)) := by
  rw [mem_boundary_support_iff]
  constructor
  · rintro ⟨D, hD, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
    refine ⟨i, ?_⟩
    rw [hi]
    exact hx
  · rintro ⟨i, hx⟩
    refine ⟨(s.boundary t).get i, ?_, hx⟩
    rw [List.get_eq_getElem]
    exact List.getElem_mem i.2

def boundary_support_union_excluding (s : tower_with_ideal_data p I m E) (j t : ℕ) :
    Set ↥(s.toblowup_sequence.blowup_sequence_term t) :=
  ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
    (((s.boundary t).get i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t))

theorem mem_boundary_support_excluding_iff (s : tower_with_ideal_data p I m E) (j t : ℕ)
    (x : ↥(s.toblowup_sequence.blowup_sequence_term t)) :
    x ∈ s.boundary_support_union_excluding j t ↔
      ∃ i : Fin (s.boundary t).length, (i : ℕ) ≠ j ∧
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t)) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t)) := hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t)) :=
      Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    exact hx'

theorem boundary_support_excluding_subset (s : tower_with_ideal_data p I m E) (j t : ℕ) :
    s.boundary_support_union_excluding j t ⊆ s.boundary_support_union t := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := (mem_boundary_support_excluding_iff s j t x).mp hx
  exact (mem_boundary_support_iff_fin s t x).mpr ⟨i, hxi⟩

end tower_with_ideal_data

structure tower_induction_hypothesis (P : ℕ → Prop) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  cert : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ∀ i, i < (A T).toblowup_sequence.length →
      ideal_sheaf_relation ((A T).toblowup_sequence.blowup_sequence_term i) ((A T).composed_projection i) ((A T).ideal i) T.mult
        ((A T).boundary_support_union i) ((A T).toblowup_sequence.center i)
  inductive_step : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    T.boundary = [] → T.multiplicity_bound_torsion_data_pullback_tower →
    (A T).toblowup_sequence.filtration_isomorphic (B T).toblowup_sequence
  base_change : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
      ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses →
      P ((T.base_change_along_field_ext L f).set_boundary E').dim →
      stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
        (A ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence (A T).toblowup_sequence
  inductive_step_5 : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
      ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses →
      P ((T.base_change_along_field_ext L f).set_boundary E').dim →
      morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
        (A ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence (A T).toblowup_sequence
  center_nonempty : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ∀ i, i < (A T).toblowup_sequence.length →
      (((A T).toblowup_sequence.center i).support : Set ↥((A T).toblowup_sequence.blowup_sequence_term i)).Nonempty
  ideal_sheaf_construction_has_property : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → (A T).terminal_ideal_is_top
  inductive_step_bound : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
    ∀ E' : List Y.IdealSheafData,
      torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
      ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
      P ((T.pullback_structure Y q h).set_boundary E').dim →
      stratification_lift h (A ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
        (A T).toblowup_sequence
  h_inductive_step_3 : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.stratum_inclusion = q →
    ∀ E' : List Y.IdealSheafData,
      torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
      ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
      P ((T.pullback_structure Y q h).set_boundary E').dim →
      morphism_respects_complexes h (A ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
        (A T).toblowup_sequence
  h_valid_tower : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ideal_sheaf_vanishing_set T.ideal T.mult = ∅ → (A T).toblowup_sequence.length = 0

theorem tower_induction_hypothesis_trivial (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : tower_induction_hypothesis P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem tower_induction_hypothesis.mono {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : tower_induction_hypothesis P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    tower_induction_hypothesis Q A B := by
  constructor
  · intro T hV hQ
    exact hs.cert T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.inductive_step T hV (hQP _ hQ)
  · intro T hV hQ L _ _ f E' h_sup_le_sup hV' hQ'
    exact hs.base_change T hV (hQP _ hQ) L f E' h_sup_le_sup hV' (hQP _ hQ')
  · intro T hV hQ L _ _ f E' h_sup_le_sup hV' hQ'
    exact hs.inductive_step_5 T hV (hQP _ hQ) L f E' h_sup_le_sup hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.center_nonempty T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.ideal_sheaf_construction_has_property T hV (hQP _ hQ)
  · intro T hV hQ Y q h _ hq E' h_sup_le_sup hV' hQ'
    exact hs.inductive_step_bound T hV (hQP _ hQ) Y q h hq E' h_sup_le_sup hV' (hQP _ hQ')
  · intro T hV hQ Y q h _ _ hq E' h_sup_le_sup hV' hQ'
    exact hs.h_inductive_step_3 T hV (hQP _ hQ) Y q h hq E' h_sup_le_sup hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.h_valid_tower T hV (hQP _ hQ)

theorem tower_induction_hypothesis.boundary_step_smooth_base_change {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : tower_induction_hypothesis P A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q)
    (hV' : (T.pullback_structure Y q h).good_hypotheses) (hP' : P (T.pullback_structure Y q h).dim) :
    stratification_lift h (A (T.pullback_structure Y q h)).toblowup_sequence (A T).toblowup_sequence :=
  hs.inductive_step_bound T hV hP Y q h hq (T.pullback_structure Y q h).boundary
    (torsion_data.equivalent_non_top.Le_refl _) hV' hP'

theorem tower_induction_hypothesis.tower_induction_smooth_surjective {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : tower_induction_hypothesis P A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.stratum_inclusion = q)
    (hV' : (T.pullback_structure Y q h).good_hypotheses) (hP' : P (T.pullback_structure Y q h).dim) :
    morphism_respects_complexes h (A (T.pullback_structure Y q h)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.h_inductive_step_3 T hV hP Y q h hq (T.pullback_structure Y q h).boundary
    (torsion_data.equivalent_non_top.Le_refl _) hV' hP'

theorem tower_induction_hypothesis.base_change_tower_inclusion {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : tower_induction_hypothesis P A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.base_change_along_field_ext L f).good_hypotheses) (hP' : P (T.base_change_along_field_ext L f).dim) :
    stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (A (T.base_change_along_field_ext L f)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.base_change T hV hP L f (T.base_change_along_field_ext L f).boundary
    (torsion_data.equivalent_non_top.Le_refl _) hV' hP'

theorem tower_induction_hypothesis.base_change_tower_strong_inclusion {P : ℕ → Prop}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hs : tower_induction_hypothesis P A B) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (hP : P T.dim) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.base_change_along_field_ext L f).good_hypotheses) (hP' : P (T.base_change_along_field_ext L f).dim) :
    morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (A (T.base_change_along_field_ext L f)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.inductive_step_5 T hV hP L f (T.base_change_along_field_ext L f).boundary
    (torsion_data.equivalent_non_top.Le_refl _) hV' hP'

structure ideal_sheaf_strong_property (P : ℕ → Prop) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop
    extends tower_induction_hypothesis P A B where
  torsion_property : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ideal_sheaf_vanishing_set ((A T).ideal (A T).toblowup_sequence.length) T.mult = ∅
  torsion_dim_property : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim →
    ∀ t, t < (A T).toblowup_sequence.length →
      ∃ J : ((A T).toblowup_sequence.blowup_sequence_term t).IdealSheafData,
        gen_generic_preservation J ∧
        (∀ x : ↥((A T).toblowup_sequence.blowup_sequence_term t), x ∉ (A T).boundary_support_union t →
          ∃ V : ((A T).toblowup_sequence.blowup_sequence_term t).Opens, x ∈ V ∧
            J.comap V.ι = ((A T).ideal t).comap V.ι) ∧
        ideal_sheaf_relation ((A T).toblowup_sequence.blowup_sequence_term t) ((A T).composed_projection t) J T.mult
          ((A T).boundary_support_union t) ((A T).toblowup_sequence.center t)

theorem ideal_sheaf_strong_property_trivial (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : ideal_sheaf_strong_property P A B :=
  ⟨tower_induction_hypothesis_trivial P hP A B,
    fun T _ hd => absurd hd (hP T.dim),
    fun T _ hd => absurd hd (hP T.dim)⟩

theorem ideal_sheaf_strong_property.mono {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : ideal_sheaf_strong_property P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    ideal_sheaf_strong_property Q A B :=
  ⟨hs.totower_induction_hypothesis.mono Q hQP,
    fun T hV hQ => hs.torsion_property T hV (hQP _ hQ),
    fun T hV hQ => hs.torsion_dim_property T hV (hQP _ hQ)⟩

structure full_inductive_property (P : ℕ → Prop) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  cert : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ i, i < (A T).toblowup_sequence.length →
      ideal_sheaf_relation_aux ((A T).toblowup_sequence.blowup_sequence_term i) ((A T).composed_projection i) ((A T).ideal i) T.mult
        ((A T).boundary_support_union i) ((A T).toblowup_sequence.center i)
  base_change : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
      ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses →
      P ((T.base_change_along_field_ext L f).set_boundary E').dim →
      ((T.base_change_along_field_ext L f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower →
      stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
        (A ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence (A T).toblowup_sequence
  inductive_step_5 : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
      ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses →
      P ((T.base_change_along_field_ext L f).set_boundary E').dim →
      ((T.base_change_along_field_ext L f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower →
      morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
        (A ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence (A T).toblowup_sequence
  pushforward : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.stratum_inclusion = q →
      ideal_sheaf_smooth_over_field T.stratum_inclusion (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).good_hypotheses →
      (T.subst Y q J ([] : List Y.IdealSheafData)).dim < T.dim →
      T.ideal = pushforward_ideal e J →
      filtration_descends_along_closed_immersion e (B (T.subst Y q J ([] : List Y.IdealSheafData))).toblowup_sequence
        (A T).toblowup_sequence
  order_le : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ i, i ≤ (A T).toblowup_sequence.length →
      ∀ x : ↥((A T).toblowup_sequence.blowup_sequence_term i), ideal_sheaf_order ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ i, i < (A T).toblowup_sequence.length →
      (((A T).toblowup_sequence.center i).support : Set ↥((A T).toblowup_sequence.blowup_sequence_term i)).Nonempty
  ideal_sheaf_construction_has_property : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower → (A T).terminal_ideal_is_top
  inductive_step_bound : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
    ∀ E' : List Y.IdealSheafData,
      torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
      ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
      P ((T.pullback_structure Y q h).set_boundary E').dim →
      ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower →
      stratification_lift h (A ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
        (A T).toblowup_sequence
  h_inductive_step_3 : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.stratum_inclusion = q →
    ∀ E' : List Y.IdealSheafData,
      torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
      ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
      P ((T.pullback_structure Y q h).set_boundary E').dim →
      ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower →
      morphism_respects_complexes h (A ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
        (A T).toblowup_sequence
  h_valid_tower : ∀ T : torsion_data.{u}, T.good_hypotheses → P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ideal_sheaf_vanishing_set T.ideal T.mult = ∅ → (A T).toblowup_sequence.length = 0

theorem full_inductive_property_trivial (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : full_inductive_property P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem full_inductive_property.mono {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : full_inductive_property P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    full_inductive_property Q A B := by
  constructor
  · intro T hV hQ hO
    exact hs.cert T hV (hQP _ hQ) hO
  · intro T hV hQ hO L _ _ f E' h_sup_le_sup hV' hQ' h_comap_bound
    exact hs.base_change T hV (hQP _ hQ) hO L f E' h_sup_le_sup hV' (hQP _ hQ') h_comap_bound
  · intro T hV hQ hO L _ _ f E' h_sup_le_sup hV' hQ' h_comap_bound
    exact hs.inductive_step_5 T hV (hQP _ hQ) hO L f E' h_sup_le_sup hV' (hQP _ hQ') h_comap_bound
  · intro T hV hQ hO hb hm Y q e _ hq theorem_aux J hV' hdim fiber_product_construction
    exact hs.pushforward T hV (hQP _ hQ) hO hb hm Y q e hq theorem_aux J hV' hdim fiber_product_construction
  · intro T hV hQ hO
    exact hs.order_le T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.center_nonempty T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.ideal_sheaf_construction_has_property T hV (hQP _ hQ) hO
  · intro T hV hQ hO Y q h _ hq E' h_sup_le_sup hV' hQ' h_comap_bound
    exact hs.inductive_step_bound T hV (hQP _ hQ) hO Y q h hq E' h_sup_le_sup hV' (hQP _ hQ') h_comap_bound
  · intro T hV hQ hO Y q h _ _ hq E' h_sup_le_sup hV' hQ' h_comap_bound
    exact hs.h_inductive_step_3 T hV (hQP _ hQ) hO Y q h hq E' h_sup_le_sup hV' (hQP _ hQ') h_comap_bound
  · intro T hV hQ hO
    exact hs.h_valid_tower T hV (hQP _ hQ) hO

theorem full_inductive_property.boundary_step_smooth_base_change {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : full_inductive_property P A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q)
    (hV' : (T.pullback_structure Y q h).good_hypotheses) (hP' : P (T.pullback_structure Y q h).dim)
    (h_comap_bound : (T.pullback_structure Y q h).multiplicity_bound_torsion_data_pullback_tower) :
    stratification_lift h (A (T.pullback_structure Y q h)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.inductive_step_bound T hV hP hO Y q h hq (T.pullback_structure Y q h).boundary
    (torsion_data.equivalent_non_top.Le_refl _) hV' hP' h_comap_bound

theorem full_inductive_property.tower_induction_smooth_surjective {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : full_inductive_property P A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.stratum_inclusion = q)
    (hV' : (T.pullback_structure Y q h).good_hypotheses) (hP' : P (T.pullback_structure Y q h).dim)
    (h_comap_bound : (T.pullback_structure Y q h).multiplicity_bound_torsion_data_pullback_tower) :
    morphism_respects_complexes h (A (T.pullback_structure Y q h)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.h_inductive_step_3 T hV hP hO Y q h hq (T.pullback_structure Y q h).boundary
    (torsion_data.equivalent_non_top.Le_refl _) hV' hP' h_comap_bound

theorem full_inductive_property.base_change_tower_inclusion {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : full_inductive_property P A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.base_change_along_field_ext L f).good_hypotheses) (hP' : P (T.base_change_along_field_ext L f).dim)
    (h_comap_bound : (T.base_change_along_field_ext L f).multiplicity_bound_torsion_data_pullback_tower) :
    stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (A (T.base_change_along_field_ext L f)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.base_change T hV hP hO L f (T.base_change_along_field_ext L f).boundary
    (torsion_data.equivalent_non_top.Le_refl _) hV' hP' h_comap_bound

theorem full_inductive_property.base_change_tower_strong_inclusion {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : full_inductive_property P A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.base_change_along_field_ext L f).good_hypotheses) (hP' : P (T.base_change_along_field_ext L f).dim)
    (h_comap_bound : (T.base_change_along_field_ext L f).multiplicity_bound_torsion_data_pullback_tower) :
    morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (A (T.base_change_along_field_ext L f)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.inductive_step_5 T hV hP hO L f (T.base_change_along_field_ext L f).boundary
    (torsion_data.equivalent_non_top.Le_refl _) hV' hP' h_comap_bound

structure boundary_step_inductive_hypothesis (P : ℕ → Prop) (j : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  base_change : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
      E'.take (j + 1) = (T.base_change_along_field_ext L f).boundary.take (j + 1) →
    ∀ hV' : ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses,
      P ((T.base_change_along_field_ext L f).set_boundary E').dim →
      ((T.base_change_along_field_ext L f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower →
      ((T.base_change_along_field_ext L f).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13 →
      j < ((T.base_change_along_field_ext L f).set_boundary E').boundary.length →
      stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
        (A ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence (A T).toblowup_sequence
  inductive_step_5 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E' →
      E'.take (j + 1) = (T.base_change_along_field_ext L f).boundary.take (j + 1) →
    ∀ hV' : ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses,
      P ((T.base_change_along_field_ext L f).set_boundary E').dim →
      ((T.base_change_along_field_ext L f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower →
      ((T.base_change_along_field_ext L f).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13 →
      j < ((T.base_change_along_field_ext L f).set_boundary E').boundary.length →
      morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
        (A ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence (A T).toblowup_sequence
  order_le : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → j < T.boundary.length →
    ∀ i, i ≤ (A T).toblowup_sequence.length →
      ∀ x : ↥((A T).toblowup_sequence.blowup_sequence_term i), ideal_sheaf_order ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → j < T.boundary.length →
    ∀ i, i < (A T).toblowup_sequence.length →
      (((A T).toblowup_sequence.center i).support : Set ↥((A T).toblowup_sequence.blowup_sequence_term i)).Nonempty
  pushforward : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ hj : j < T.boundary.length, T.mult = 1 →
    ∀ J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData,
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).good_hypotheses →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).dim < T.dim →
      T.ideal = pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J →
      filtration_descends_along_closed_immersion (T.boundary.get ⟨j, hj⟩).subschemeι
        (B (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
            ((T.boundary.eraseIdx j).map
              (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)))).toblowup_sequence
        (A T).toblowup_sequence
  shape : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ hj : j < T.boundary.length,
    ∃ (D : ∀ t : ℕ, ((A T).toblowup_sequence.blowup_sequence_term t).IdealSheafData) (b : Bool),
      (∀ t ≤ (A T).toblowup_sequence.length, ideal_sheaf_smooth_over_field ((A T).composed_projection t) (D t)) ∧
      D 0 = (T.boundary.get ⟨j, hj⟩).comap (A T).toblowup_sequence.isoZero.hom ∧
      (∀ t < (A T).toblowup_sequence.length,
        (((A T).toblowup_sequence.center t).support : Set ↥((A T).toblowup_sequence.blowup_sequence_term t)) ⊆
          (((D t).support : Set ↥((A T).toblowup_sequence.blowup_sequence_term t)))) ∧
      (b = true →
        0 < (A T).toblowup_sequence.length ∧
        IsOpen ((D 0).subschemeι.base ⁻¹'
          ((((A T).toblowup_sequence.center 0).support : Set ↥((A T).toblowup_sequence.blowup_sequence_term 0)))) ∧
        D 1 = (D 0).comap ((A T).toblowup_sequence.blowup_sequence_step 0)) ∧
      (∀ t < (A T).toblowup_sequence.length, ¬ (b = true ∧ t = 0) →
        D (t + 1) = ideal_sheaf_data_ker_of_morphism ((A T).toblowup_sequence.blowup_sequence_step t)
          ((A T).toblowup_sequence.center t) (D t)) ∧
      (ideal_sheaf_vanishing_set (A T).terminal_ideal T.mult ∩
        (((D (A T).toblowup_sequence.length).support :
          Set ↥((A T).toblowup_sequence.blowup_sequence_term (A T).toblowup_sequence.length)))) = ∅ ∧
      (∀ t < (A T).toblowup_sequence.length, ¬ (b = true ∧ t = 0) →
        ∃ J : (D t).subscheme.IdealSheafData,
          gen_generic_preservation J ∧
          (∀ x : ↥(D t).subscheme,
            (D t).subschemeι.base x ∉ (A T).boundary_support_union_excluding j t →
            ∃ V : (D t).subscheme.Opens, x ∈ V ∧
              J.comap V.ι = (((A T).ideal t).comap (D t).subschemeι).comap V.ι) ∧
          ideal_sheaf_relation (D t).subscheme ((D t).subschemeι ≫ (A T).composed_projection t) J T.mult
            ((D t).subschemeι.base ⁻¹' (A T).boundary_support_union_excluding j t)
            (((A T).toblowup_sequence.center t).comap (D t).subschemeι))
  inductive_step_bound : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
    ∀ E' : List Y.IdealSheafData,
      torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
      E'.take (j + 1) = (T.pullback_structure Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses,
      P ((T.pullback_structure Y q h).set_boundary E').dim →
      ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower →
      ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13 →
      j < ((T.pullback_structure Y q h).set_boundary E').boundary.length →
      stratification_lift h (A ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
        (A T).toblowup_sequence
  h_inductive_step_3 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.stratum_inclusion = q →
    ∀ E' : List Y.IdealSheafData,
      torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
      E'.take (j + 1) = (T.pullback_structure Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses,
      P ((T.pullback_structure Y q h).set_boundary E').dim →
      ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower →
      ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13 →
      j < ((T.pullback_structure Y q h).set_boundary E').boundary.length →
      morphism_respects_complexes h (A ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
        (A T).toblowup_sequence
  h_valid_tower : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), P T.dim →
    T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 → j < T.boundary.length →
    ideal_sheaf_vanishing_set T.ideal T.mult = ∅ → (A T).toblowup_sequence.length = 0

theorem boundary_step_hypothesis_trivial (P : ℕ → Prop) (hP : ∀ n, ¬ P n) (j : ℕ)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : boundary_step_inductive_hypothesis P j A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem boundary_step_inductive_hypothesis.mono {P : ℕ → Prop} {j : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : boundary_step_inductive_hypothesis P j A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    boundary_step_inductive_hypothesis Q j A B := by
  constructor
  · intro T hV hQ hO hD hj L _ _ f E' h_sup_le_sup h_extra_hypothesis_2 hV' hQ' h_comap_bound hD' hj'
    exact hs.base_change T hV (hQP _ hQ) hO hD hj L f E' h_sup_le_sup h_extra_hypothesis_2 hV' (hQP _ hQ') h_comap_bound hD' hj'
  · intro T hV hQ hO hD hj L _ _ f E' h_sup_le_sup h_extra_hypothesis_2 hV' hQ' h_comap_bound hD' hj'
    exact hs.inductive_step_5 T hV (hQP _ hQ) hO hD hj L f E' h_sup_le_sup h_extra_hypothesis_2 hV' (hQP _ hQ') h_comap_bound
      hD' hj'
  · intro T hV hQ hO hD hj
    exact hs.order_le T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj
    exact hs.center_nonempty T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj hm J hV' hdim fiber_product_construction
    exact hs.pushforward T hV (hQP _ hQ) hO hD hj hm J hV' hdim fiber_product_construction
  · intro T hV hQ hO hD hj
    exact hs.shape T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj Y q h _ hq E' h_sup_le_sup h_extra_hypothesis_2 hV' hQ' h_comap_bound hD' hj'
    exact hs.inductive_step_bound T hV (hQP _ hQ) hO hD hj Y q h hq E' h_sup_le_sup h_extra_hypothesis_2 hV' (hQP _ hQ')
      h_comap_bound hD' hj'
  · intro T hV hQ hO hD hj Y q h _ _ hq E' h_sup_le_sup h_extra_hypothesis_2 hV' hQ' h_comap_bound hD' hj'
    exact hs.h_inductive_step_3 T hV (hQP _ hQ) hO hD hj Y q h hq E' h_sup_le_sup h_extra_hypothesis_2 hV'
      (hQP _ hQ') h_comap_bound hD' hj'
  · intro T hV hQ hO hD hj hcs
    exact hs.h_valid_tower T hV (hQP _ hQ) hO hD hj hcs

theorem boundary_step_inductive_hypothesis.boundary_step_smooth_base_change {P : ℕ → Prop} {j : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hs : boundary_step_inductive_hypothesis P j A B) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (hP : P T.dim) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q)
    (hV' : (T.pullback_structure Y q h).good_hypotheses) (hP' : P (T.pullback_structure Y q h).dim)
    (h_comap_bound : (T.pullback_structure Y q h).multiplicity_bound_torsion_data_pullback_tower)
    (hD' : (T.pullback_structure Y q h).finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (hj' : j < (T.pullback_structure Y q h).boundary.length) :
    stratification_lift h (A (T.pullback_structure Y q h)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.inductive_step_bound T hV hP hO hD hj Y q h hq (T.pullback_structure Y q h).boundary
    (torsion_data.equivalent_non_top.Le_refl _) rfl hV' hP' h_comap_bound hD' hj'

theorem boundary_step_inductive_hypothesis.tower_induction_smooth_surjective {P : ℕ → Prop} {j : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hs : boundary_step_inductive_hypothesis P j A B) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (hP : P T.dim) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.stratum_inclusion = q)
    (hV' : (T.pullback_structure Y q h).good_hypotheses) (hP' : P (T.pullback_structure Y q h).dim)
    (h_comap_bound : (T.pullback_structure Y q h).multiplicity_bound_torsion_data_pullback_tower)
    (hD' : (T.pullback_structure Y q h).finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (hj' : j < (T.pullback_structure Y q h).boundary.length) :
    morphism_respects_complexes h (A (T.pullback_structure Y q h)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.h_inductive_step_3 T hV hP hO hD hj Y q h hq (T.pullback_structure Y q h).boundary
    (torsion_data.equivalent_non_top.Le_refl _) rfl hV' hP' h_comap_bound hD' hj'

theorem boundary_step_inductive_hypothesis.base_change_tower_inclusion {P : ℕ → Prop} {j : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hs : boundary_step_inductive_hypothesis P j A B) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (hP : P T.dim) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.base_change_along_field_ext L f).good_hypotheses) (hP' : P (T.base_change_along_field_ext L f).dim)
    (h_comap_bound : (T.base_change_along_field_ext L f).multiplicity_bound_torsion_data_pullback_tower)
    (hD' : (T.base_change_along_field_ext L f).finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (hj' : j < (T.base_change_along_field_ext L f).boundary.length) :
    stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (A (T.base_change_along_field_ext L f)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.base_change T hV hP hO hD hj L f (T.base_change_along_field_ext L f).boundary
    (torsion_data.equivalent_non_top.Le_refl _) rfl hV' hP' h_comap_bound hD' hj'

theorem boundary_step_inductive_hypothesis.base_change_tower_strong_inclusion {P : ℕ → Prop} {j : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hs : boundary_step_inductive_hypothesis P j A B) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (hP : P T.dim) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.base_change_along_field_ext L f).good_hypotheses) (hP' : P (T.base_change_along_field_ext L f).dim)
    (h_comap_bound : (T.base_change_along_field_ext L f).multiplicity_bound_torsion_data_pullback_tower)
    (hD' : (T.base_change_along_field_ext L f).finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (hj' : j < (T.base_change_along_field_ext L f).boundary.length) :
    morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (A (T.base_change_along_field_ext L f)).toblowup_sequence (A T).toblowup_sequence := by
  exact hs.inductive_step_5 T hV hP hO hD hj L f (T.base_change_along_field_ext L f).boundary
    (torsion_data.equivalent_non_top.Le_refl _) rfl hV' hP' h_comap_bound hD' hj'

structure concatenation_compatibility (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  shift : ∀ (T : torsion_data.{u}), P T.dim → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion, T.finite_type_multiplicity_condition hft →
    ∀ (E₁ E₂ E₁' E₂' : List T.scheme.IdealSheafData) (D : T.scheme.IdealSheafData),
      torsion_data.equivalent_non_top E₁ E₁' → torsion_data.equivalent_non_top E₂ E₂' →
      (T.set_boundary (E₁ ++ D :: E₂)).good_hypotheses →
      (T.set_boundary (E₁' ++ D :: E₂')).good_hypotheses →
      ((A E₁.length) (T.set_boundary (E₁ ++ D :: E₂))).toblowup_sequence.filtration_isomorphic
        ((A E₁'.length) (T.set_boundary (E₁' ++ D :: E₂'))).toblowup_sequence

theorem concatenation_compatibility_trivial (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : concatenation_compatibility P A := by
  constructor
  exact fun T hd => absurd hd (hP T.dim)

theorem concatenation_compatibility.mono {P : ℕ → Prop} {A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : concatenation_compatibility P A) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    concatenation_compatibility Q A := by
  refine ⟨?_⟩
  intro T hq_exists hO hft hD E₁ E₂ E₁' E₂' D h_divisor_bound_2 h_equiv_non_top_3 hV hV'
  exact hs.shift T (hQP _ hq_exists) hO hft hD E₁ E₂ E₁' E₂' D h_divisor_bound_2 h_equiv_non_top_3 hV hV'

def exists_smooth_morphism_property (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∃ q : W ⟶ Spec (CommRingCat.of k), ideal_sheaf_relation W q I m Mem Z

theorem exists_smooth_morphism_property_iff (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData)
    (m : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData) :
    exists_smooth_morphism_property k W I m Mem Z ↔
      ∃ q : W ⟶ Spec (CommRingCat.of k), ideal_sheaf_relation W q I m Mem Z := Iff.rfl

theorem exists_smooth_morphism_property_intro {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ideal_sheaf_relation W q I m Mem Z) : exists_smooth_morphism_property k W I m Mem Z :=
  ⟨q, h⟩

theorem exists_smooth_morphism_property_support_subset {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    exists_smooth_morphism_property k W I m Mem Z :=
  ⟨q, ideal_sheaf_relation.mk_2 h⟩

theorem exists_smooth_morphism_property_high_multiplicity {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) : exists_smooth_morphism_property k W I m Mem Z :=
  ⟨q, ideal_sheaf_relation.cubic_growth_dominance hm⟩

theorem exists_smooth_morphism_property_enlarge_mem {k : Type u} [Field k] {W : Scheme.{u}}
    {I : W.IdealSheafData} {m : ℕ} {Mem mem_set_x : Set ↥W} {Z : W.IdealSheafData}
    (h : exists_smooth_morphism_property k W I m Mem Z) (hsub : Mem ⊆ mem_set_x) : exists_smooth_morphism_property k W I m mem_set_x Z := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, ideal_sheaf_mem_enlarge hsub hq⟩

theorem tower_induction_hypothesis.tower_step_multiplicity_center {P : ℕ → Prop} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hs : tower_induction_hypothesis P A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (t : ℕ) (ht : t < (A T).toblowup_sequence.length) :
    exists_smooth_morphism_property T.base ((A T).toblowup_sequence.blowup_sequence_term t) ((A T).ideal t) T.mult
      ((A T).boundary_support_union t) ((A T).toblowup_sequence.center t) :=
  ⟨(A T).composed_projection t, hs.cert T hV hP t ht⟩

end ideal_sheaf_smooth_resolution

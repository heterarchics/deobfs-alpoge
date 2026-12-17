import Mathlib
import Background.ideal_sheaf_lifting
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem normalized_blowup.computable_rep_preserved_under_eq {A A' B B' : Scheme.{u}} {π : A ⟶ B} {J : B.IdealSheafData}
    (h : normalized_blowup π J) (hA : A = A') (hB : B = B') :
    normalized_blowup (eqToHom hA.symm ≫ π ≫ eqToHom hB) (J.comap (eqToHom hB.symm)) := by
  subst hA
  subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h

namespace scheme_tower

variable {X : Scheme.{u}}

theorem proj_eq_to_hom_of_eq (d : scheme_tower X) {n n' : ℕ} (h : n = n') :
    proj d n = eqToHom (congrArg d.obj h) ≫ proj d n' := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable (s : scheme_tower X) (t : scheme_tower (s.obj s.length))

def concat_diagram_obj (i : ℕ) : Scheme.{u} :=
  if i ≤ s.length then s.obj i else t.obj (i - s.length)

theorem concat_diagram_obj_of_le_length {i : ℕ} (h : i ≤ s.length) : concat_diagram_obj s t i = s.obj i := if_pos h

theorem concat_diagram_obj_of_gt_length {i : ℕ} (h : s.length < i) :
    concat_diagram_obj s t i = t.obj (i - s.length) := if_neg (not_le.2 h)

theorem concat_diagram_obj_zero : concat_diagram_obj s t 0 = s.obj 0 := concat_diagram_obj_of_le_length s t (Nat.zero_le _)

theorem concat_diagram_obj_succ_lt_length {i : ℕ} (h : i < s.length) :
    concat_diagram_obj s t (i + 1) = s.obj (i + 1) :=
  concat_diagram_obj_of_le_length s t (by omega)

theorem concat_diagram_obj_at_length {i : ℕ} (h : i = s.length) : concat_diagram_obj s t i = s.obj s.length := by
  subst h
  exact concat_diagram_obj_of_le_length s t le_rfl

theorem concat_diagram_obj_succ_at_length {i : ℕ} (h : i = s.length) :
    concat_diagram_obj s t (i + 1) = t.obj 1 := by
  subst h
  have h2 : s.length + 1 - s.length = 1 := by omega
  rw [concat_diagram_obj_of_gt_length s t (by omega), h2]

theorem concat_diagram_obj_succ_gt_length {i : ℕ} (h : s.length < i) :
    concat_diagram_obj s t (i + 1) = t.obj (i - s.length + 1) := by
  have h2 : i + 1 - s.length = i - s.length + 1 := by omega
  rw [concat_diagram_obj_of_gt_length s t (by omega), h2]

def concat_map_morphism (i : ℕ) : concat_diagram_obj s t (i + 1) ⟶ concat_diagram_obj s t i :=
  if h : i < s.length then
    eqToHom (concat_diagram_obj_succ_lt_length s t h) ≫ s.map i ≫ eqToHom (concat_diagram_obj_of_le_length s t (le_of_lt h)).symm
  else if h2 : s.length < i then
    eqToHom (concat_diagram_obj_succ_gt_length s t h2) ≫ t.map (i - s.length) ≫
      eqToHom (concat_diagram_obj_of_gt_length s t h2).symm
  else
    eqToHom (concat_diagram_obj_succ_at_length s t (by omega)) ≫ t.map 0 ≫ t.isoZero.hom ≫
      eqToHom (concat_diagram_obj_at_length s t (by omega)).symm

def concat_center (i : ℕ) : (concat_diagram_obj s t i).IdealSheafData :=
  if h : i < s.length then (s.center i).comap (eqToHom (concat_diagram_obj_of_le_length s t (le_of_lt h)))
  else if h2 : s.length < i then (t.center (i - s.length)).comap (eqToHom (concat_diagram_obj_of_gt_length s t h2))
  else ((t.center 0).comap t.isoZero.inv).comap (eqToHom (concat_diagram_obj_at_length s t (by omega)))

theorem concat_map_compat (i : ℕ) (hi : i < s.length + t.length) :
    normalized_blowup (concat_map_morphism s t i) (concat_center s t i) := by
  rcases lt_trichotomy i s.length with h | h | h
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : concat_map_morphism s t i =
        eqToHom (concat_diagram_obj_succ_lt_length s t h) ≫ s.map i ≫
          eqToHom (concat_diagram_obj_of_le_length s t (le_of_lt h)).symm := dif_pos h
    have center_eq_comap_3 : concat_center s t i =
        (s.center i).comap (eqToHom (concat_diagram_obj_of_le_length s t (le_of_lt h))) := dif_pos h
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, center_eq_comap_3]
    exact normalized_blowup.computable_rep_preserved_under_eq (s.blowup_map i h) (concat_diagram_obj_succ_lt_length s t h).symm
      (concat_diagram_obj_of_le_length s t (le_of_lt h)).symm
  · subst h
    have ht : 0 < t.length := by omega
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : concat_map_morphism s t s.length =
        eqToHom (concat_diagram_obj_succ_at_length s t (rfl : s.length = s.length)) ≫ t.map 0 ≫
          t.isoZero.hom ≫
            eqToHom (concat_diagram_obj_at_length s t (rfl : s.length = s.length)).symm :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    have center_eq_comap_3 : concat_center s t s.length =
        ((t.center 0).comap t.isoZero.inv).comap
          (eqToHom (concat_diagram_obj_at_length s t (rfl : s.length = s.length))) :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, center_eq_comap_3, ← Category.assoc (t.map 0) t.isoZero.hom]
    exact normalized_blowup.computable_rep_preserved_under_eq (normalized_blowup.lifting_property_iso_invariance (t.blowup_map 0 ht) t.isoZero)
      (concat_diagram_obj_succ_at_length s t (rfl : s.length = s.length)).symm
      (concat_diagram_obj_at_length s t (rfl : s.length = s.length)).symm
  · have hlt : i - s.length < t.length := by omega
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : concat_map_morphism s t i =
        eqToHom (concat_diagram_obj_succ_gt_length s t h) ≫             t.map (i - s.length) ≫
          eqToHom (concat_diagram_obj_of_gt_length s t h).symm :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    have center_eq_comap_3 : concat_center s t i =
        (t.center (i - s.length)).comap (eqToHom (concat_diagram_obj_of_gt_length s t h)) :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, center_eq_comap_3]
    exact normalized_blowup.computable_rep_preserved_under_eq (t.blowup_map (i - s.length) hlt)
      (concat_diagram_obj_succ_gt_length s t h).symm (concat_diagram_obj_of_gt_length           s t h).symm

def build_combined_tower : scheme_tower X where
  length := s.length + t.length
  obj := concat_diagram_obj s t
  map := concat_map_morphism s t
  isoZero := eqToIso (concat_diagram_obj_zero s t) ≪≫ s.isoZero
  center := concat_center s t
  blowup_map := fun i hi => concat_map_compat s t i hi

@[simp]
theorem concat_length_eq : (s.build_combined_tower t).length = s.length + t.length := rfl

theorem concat_obj_leq_length {i : ℕ} (h : i ≤ s.length) : (s.build_combined_tower t).obj i = s.obj i :=
  concat_diagram_obj_of_le_length s t h

theorem concat_obj_gt_length {i : ℕ} (h : s.length < i) :
    (s.build_combined_tower t).obj i = t.obj (i - s.length) :=
  concat_diagram_obj_of_gt_length s t h

theorem concat_obj_zero : (s.build_combined_tower t).obj 0 = s.obj 0 := concat_diagram_obj_zero s t

theorem concat_obj_succ_lt_length {i : ℕ} (h : i < s.length) :
    (s.build_combined_tower t).obj (i + 1) = s.obj (i + 1) :=
  concat_diagram_obj_succ_lt_length s t h

theorem concat_obj_succ_gt_length {i : ℕ} (h : s.length < i) :
    (s.build_combined_tower t).obj (i + 1) = t.obj (i - s.length + 1) :=
  concat_diagram_obj_succ_gt_length s t h

theorem concat_obj_boundary : (s.build_combined_tower t).obj (s.length + 1) = t.obj 1 :=
  concat_diagram_obj_succ_at_length s t rfl

theorem concat_obj_last (h : 0 < t.length) :
    (s.build_combined_tower t).obj (s.length + t.length) = t.obj t.length := by
  have h2 : s.length + t.length - s.length = t.length := by omega
  show concat_diagram_obj s t (s.length + t.length) = t.obj t.length
  rw [concat_diagram_obj_of_gt_length s t (by omega), h2]

theorem concat_iso_zero_hom :
    (s.build_combined_tower t).isoZero.hom = eqToHom (concat_obj_zero s t) ≫ s.isoZero.hom := rfl

theorem concat_map_lt_length {i : ℕ} (h : i < s.length) :
    (s.build_combined_tower t).map i =
      eqToHom (concat_obj_succ_lt_length s t h) ≫ s.map i ≫
        eqToHom (concat_obj_leq_length s t (le_of_lt h)).symm := by
  exact dif_pos h

theorem concat_map_gt_length {i : ℕ} (h : s.length < i) :
    (s.build_combined_tower t).map i =
      eqToHom (concat_obj_succ_gt_length s t h) ≫ t.map (i - s.length) ≫
        eqToHom (concat_obj_gt_length s t h).symm := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem concat_map_at_length :
    (s.build_combined_tower t).map s.length =
      eqToHom (concat_obj_boundary s t) ≫ t.map 0 ≫ t.isoZero.hom ≫
        eqToHom (concat_obj_leq_length s t (le_refl s.length)).symm := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem center_of_append_below_length {i : ℕ} (h : i < s.length) :
    (s.build_combined_tower t).center i = (s.center i).comap (eqToHom (concat_obj_leq_length s t (le_of_lt h))) := by
  exact dif_pos h

theorem center_of_append_above_length {i : ℕ} (h : s.length < i) :
    (s.build_combined_tower t).center i =
      (t.center (i - s.length)).comap (eqToHom (concat_obj_gt_length s t h)) := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem center_of_append_at_length :
    (s.build_combined_tower t).center s.length =
      ((t.center 0).comap t.isoZero.inv).comap
        (eqToHom (concat_obj_leq_length s t (le_refl s.length))) := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem proj_of_append_le_length {i : ℕ} (h : i ≤ s.length) :
    proj (s.build_combined_tower t) i = eqToHom (concat_obj_leq_length s t h) ≫ proj s i := by
  revert h
  induction i with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    have hn : n < s.length := h
    rw [proj_succ, ih (le_of_lt hn), concat_map_lt_length s t hn, proj_succ]
    simp

private theorem map_eq_hom_of_index_eq {Y : Scheme.{u}} (d : scheme_tower Y) {n n' : ℕ} (h : n = n')
    (e1 : d.obj (n + 1) = d.obj (n' + 1)) (e2 : d.obj n' = d.obj n) :
    d.map n = eqToHom e1 ≫ d.map n' ≫ eqToHom e2 := by
  subst h
  simp

private theorem obj_of_append_beyond_length {Y : Scheme.{u}} (a : scheme_tower Y)
    (b : scheme_tower (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1) :
    (a.build_combined_tower b).obj i = b.obj (j + 1) := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [concat_obj_gt_length a b hgt, hsub]

private theorem map_of_append_beyond_length {Y : Scheme.{u}} (a : scheme_tower Y)
    (b : scheme_tower (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1)
    (e1 : (a.build_combined_tower b).obj (i + 1) = b.obj (j + 1 + 1))
    (e2 : b.obj (j + 1) = (a.build_combined_tower b).obj i) :
    (a.build_combined_tower b).map i = eqToHom e1 ≫ b.map (j + 1) ≫ eqToHom e2 := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [concat_map_gt_length a b hgt, map_eq_hom_of_index_eq b hsub (by rw [hsub]) (by rw [hsub])]
  simp

private theorem proj_of_concat {Y : Scheme.{u}} (a : scheme_tower Y)
    (b : scheme_tower (a.obj a.length)) :
    ∀ (j i : ℕ), i = a.length + j + 1 → ∀ (e : (a.build_combined_tower b).obj i = b.obj (j + 1)),
      proj (a.build_combined_tower b) i = eqToHom e ≫ proj b (j + 1) ≫ proj a a.length := by
  intro j
  induction j with
  | zero =>
      intro i hi e
      have hi' : i = a.length + 1 := by omega
      subst hi'
      rw [proj_succ (a.build_combined_tower b) a.length, concat_map_at_length a b,
        proj_of_append_le_length a b le_rfl, proj_succ b 0, proj_zero_2 b]
      simp
  | succ n ih =>
      intro i hi e
      have hi' : i = a.length + n + 1 + 1 := by omega
      subst hi'
      rw [proj_succ (a.build_combined_tower b) (a.length + n + 1),
        map_of_append_beyond_length a b (a.length + n + 1) n rfl
          (obj_of_append_beyond_length a b (a.length + n + 1 + 1) (n + 1) (by omega))
          (obj_of_append_beyond_length a b (a.length + n + 1) n rfl).symm,
        ih (a.length + n + 1) rfl (obj_of_append_beyond_length a b (a.length + n + 1) n rfl),
        proj_succ b (n + 1)]
      simp

theorem proj_of_append_gt_length {i : ℕ} (h : s.length < i) :
    proj (s.build_combined_tower t) i =
      eqToHom (concat_obj_gt_length s t h) ≫ proj t (i - s.length) ≫ proj s s.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = s.length + j + 1 := ⟨i - s.length - 1, by omega⟩
  have hsub : s.length + j + 1 - s.length = j + 1 := by omega
  rw [proj_eq_to_hom_of_eq t hsub,
    proj_of_concat s t j (s.length + j + 1) rfl
      (obj_of_append_beyond_length s t (s.length + j + 1) j rfl)]
  simp

end scheme_tower

structure ideal_sheaf_data_compat_class : Prop where
  smooth_comap_ideal_sheaf_sing_locus_pullback : ∀ {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ),
    ideal_sheaf_vanishing_set (J.comap e.hom) n = ⇑e.hom.base ⁻¹' ideal_sheaf_vanishing_set J n
  smooth_pullback_membership_relation : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData), locally_generated_by_chart q Z F →
      locally_generated_by_chart (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom))
  scheme_morphism_compat : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) →
      AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q)
  iso_compat : ∀ {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData),
    ideal_sheaf_data_ker_of_morphism (π ≫ e.hom) Z D = ideal_sheaf_data_ker_of_morphism π (Z.comap e.hom) (D.comap e.hom)

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

variable (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
  (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.toscheme_tower.length ≫ p) (s.ideal s.toscheme_tower.length) m
    (s.boundary s.toscheme_tower.length))

def tow_closure_append_def : scheme_tower X := s.toscheme_tower.build_combined_tower t.toscheme_tower

@[simp]
theorem tow_closure_append_length :
    (s.tow_closure_append_def t).length = s.toscheme_tower.length + t.toscheme_tower.length := rfl

theorem tow_closure_append_obj_le_length {i : ℕ} (h : i ≤ s.toscheme_tower.length) :
    (s.tow_closure_append_def t).obj i = s.toscheme_tower.obj i :=
  scheme_tower.concat_obj_leq_length s.toscheme_tower t.toscheme_tower h

theorem tow_closure_append_obj_gt_length {i : ℕ} (h : s.toscheme_tower.length < i) :
    (s.tow_closure_append_def t).obj i = t.toscheme_tower.obj (i - s.toscheme_tower.length) :=
  scheme_tower.concat_obj_gt_length s.toscheme_tower t.toscheme_tower h

theorem tow_closure_append_obj_zero : (s.tow_closure_append_def t).obj 0 = s.toscheme_tower.obj 0 :=
  scheme_tower.concat_obj_zero s.toscheme_tower t.toscheme_tower

theorem tow_closure_append_obj_succ_le_length {i : ℕ} (h : i < s.toscheme_tower.length) :
    (s.tow_closure_append_def t).obj (i + 1) = s.toscheme_tower.obj (i + 1) :=
  scheme_tower.concat_obj_succ_lt_length s.toscheme_tower t.toscheme_tower h

theorem pushout_obj_beyond_source_length {i : ℕ} (h : s.toscheme_tower.length < i) :
    (s.tow_closure_append_def t).obj (i + 1) =
      t.toscheme_tower.obj (i - s.toscheme_tower.length + 1) :=
  scheme_tower.concat_obj_succ_gt_length s.toscheme_tower t.toscheme_tower h

theorem pushout_obj_at_source_length_succ :
    (s.tow_closure_append_def t).obj (s.toscheme_tower.length + 1) = t.toscheme_tower.obj 1 :=
  scheme_tower.concat_obj_boundary s.toscheme_tower t.toscheme_tower

theorem pushout_obj_at_combined_length (h : 0 < t.toscheme_tower.length) :
    (s.tow_closure_append_def t).obj (s.toscheme_tower.length + t.toscheme_tower.length) =
      t.toscheme_tower.obj t.toscheme_tower.length :=
  scheme_tower.concat_obj_last s.toscheme_tower t.toscheme_tower h

theorem pushout_iso_zero_hom :
    (s.tow_closure_append_def t).isoZero.hom =
      eqToHom (tow_closure_append_obj_zero s t) ≫ s.toscheme_tower.isoZero.hom := rfl

theorem pushout_map_below_source_length {i : ℕ} (h : i < s.toscheme_tower.length) :
    (s.tow_closure_append_def t).map i =
      eqToHom (tow_closure_append_obj_succ_le_length s t h) ≫ s.toscheme_tower.map i ≫
        eqToHom (tow_closure_append_obj_le_length s t (le_of_lt h)).symm :=
  scheme_tower.concat_map_lt_length s.toscheme_tower t.toscheme_tower h

theorem pushout_map_beyond_source_length {i : ℕ} (h : s.toscheme_tower.length < i) :
    (s.tow_closure_append_def t).map i =
      eqToHom (pushout_obj_beyond_source_length s t h) ≫
        t.toscheme_tower.map (i - s.toscheme_tower.length) ≫
        eqToHom (tow_closure_append_obj_gt_length s t h).symm :=
  scheme_tower.concat_map_gt_length s.toscheme_tower t.toscheme_tower h

theorem pushout_map_at_source_length :
    (s.tow_closure_append_def t).map s.toscheme_tower.length =
      eqToHom (pushout_obj_at_source_length_succ s t) ≫ t.toscheme_tower.map 0 ≫
        t.toscheme_tower.isoZero.hom ≫
        eqToHom (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length)).symm :=
  scheme_tower.concat_map_at_length s.toscheme_tower t.toscheme_tower

theorem pushout_center_below_source_length {i : ℕ} (h : i < s.toscheme_tower.length) :
    (s.tow_closure_append_def t).center i =
      (s.toscheme_tower.center i).comap (eqToHom (tow_closure_append_obj_le_length s t (le_of_lt h))) :=
  scheme_tower.center_of_append_below_length s.toscheme_tower t.toscheme_tower h

theorem pushout_center_beyond_source_length {i : ℕ} (h : s.toscheme_tower.length < i) :
    (s.tow_closure_append_def t).center i =
      (t.toscheme_tower.center (i - s.toscheme_tower.length)).comap
        (eqToHom (tow_closure_append_obj_gt_length s t h)) :=
  scheme_tower.center_of_append_above_length s.toscheme_tower t.toscheme_tower h

theorem pushout_center_at_source_length :
    (s.tow_closure_append_def t).center s.toscheme_tower.length =
      ((t.toscheme_tower.center 0).comap t.toscheme_tower.isoZero.inv).comap
        (eqToHom (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length))) :=
  scheme_tower.center_of_append_at_length s.toscheme_tower t.toscheme_tower

def pushout_proj_to_target (i : ℕ) : (s.tow_closure_append_def t).obj i ⟶ X :=
  if h : i ≤ s.toscheme_tower.length then
    eqToHom (tow_closure_append_obj_le_length s t h) ≫ s.proj i
  else
    eqToHom (tow_closure_append_obj_gt_length s t (not_le.1 h)) ≫ t.proj (i - s.toscheme_tower.length) ≫
      s.proj s.toscheme_tower.length

theorem pushout_proj_within_source_length {i : ℕ} (h : i ≤ s.toscheme_tower.length) :
    s.pushout_proj_to_target t i = eqToHom (tow_closure_append_obj_le_length s t h) ≫ s.proj i :=
  dif_pos h

theorem pushout_proj_beyond_source_length {i : ℕ} (h : s.toscheme_tower.length < i) :
    s.pushout_proj_to_target t i =
      eqToHom (tow_closure_append_obj_gt_length s t h) ≫ t.proj (i - s.toscheme_tower.length) ≫
        s.proj s.toscheme_tower.length :=
  dif_neg (not_le.2 h)

def pushout_ideal_data (i : ℕ) : ((s.tow_closure_append_def t).obj i).IdealSheafData :=
  if h : i ≤ s.toscheme_tower.length then
    (s.ideal i).comap (eqToHom (tow_closure_append_obj_le_length s t h))
  else
    (t.ideal (i - s.toscheme_tower.length)).comap (eqToHom (tow_closure_append_obj_gt_length s t (not_le.1 h)))

theorem pushout_ideal_within_source_length {i : ℕ} (h : i ≤ s.toscheme_tower.length) :
    s.pushout_ideal_data t i = (s.ideal i).comap (eqToHom (tow_closure_append_obj_le_length s t h)) :=
  dif_pos h

theorem pushout_ideal_beyond_source_length {i : ℕ} (h : s.toscheme_tower.length < i) :
    s.pushout_ideal_data t i =
      (t.ideal (i - s.toscheme_tower.length)).comap (eqToHom (tow_closure_append_obj_gt_length s t h)) :=
  dif_neg (not_le.2 h)

private theorem comap_eq_of_index_eq_tower_step_data_construction {A : Scheme.{u}} (F : ℕ → Scheme.{u})
    (G : ∀ n : ℕ, (F n).IdealSheafData) {i j : ℕ} (hij : i = j)
    (hi : A = F i) (hj : A = F j) :
    (G i).comap (eqToHom hi) = (G j).comap (eqToHom hj) := by
  subst hij
  rfl

theorem boundary_succ_eq_comap :
    s.pushout_ideal_data t (s.toscheme_tower.length + 1) =
      (t.ideal 1).comap (eqToHom (pushout_obj_at_source_length_succ s t)) := by
  have hlt : s.toscheme_tower.length < s.toscheme_tower.length + 1 := Nat.lt_succ_self _
  refine (pushout_ideal_beyond_source_length s t hlt).trans ?_
  exact comap_eq_of_index_eq_tower_step_data_construction (fun n => t.toscheme_tower.obj n)
    (fun n => t.ideal n) (by omega) (tow_closure_append_obj_gt_length s t hlt)
    (pushout_obj_at_source_length_succ s t)

def boundary_list (i : ℕ) : List ((s.tow_closure_append_def t).obj i).IdealSheafData :=
  if h : i ≤ s.toscheme_tower.length then
    (s.boundary i).map (fun D => D.comap (eqToHom (tow_closure_append_obj_le_length s t h)))
  else
    (t.boundary (i - s.toscheme_tower.length)).map
      (fun D => D.comap (eqToHom (tow_closure_append_obj_gt_length s t (not_le.1 h))))

theorem boundary_list_le_length {i : ℕ} (h : i ≤ s.toscheme_tower.length) :
    s.boundary_list t i =
      (s.boundary i).map (fun D => D.comap (eqToHom (tow_closure_append_obj_le_length s t h))) :=
  dif_pos h

theorem boundary_list_gt_length {i : ℕ} (h : s.toscheme_tower.length < i) :
    s.boundary_list t i =
      (t.boundary (i - s.toscheme_tower.length)).map
        (fun D => D.comap (eqToHom (tow_closure_append_obj_gt_length s t h))) :=
  dif_neg (not_le.2 h)

private theorem list_map_comap_eq_of_index_eq {A : Scheme.{u}}
    {F : ℕ → Scheme.{u}} (B : ∀ n : ℕ, List (F n).IdealSheafData) (i j : ℕ) (hij : i = j)
    (e : A = F i) (e' : A = F j) :
    (B i).map (fun D => D.comap (eqToHom e)) = (B j).map (fun D => D.comap (eqToHom e')) := by
  subst hij
  rfl

theorem boundary_list_succ_eq_map :
    s.boundary_list t (s.toscheme_tower.length + 1) =
      (t.boundary 1).map (fun D => D.comap (eqToHom (pushout_obj_at_source_length_succ s t))) := by
  have hlt : s.toscheme_tower.length < s.toscheme_tower.length + 1 := Nat.lt_succ_self _
  refine (boundary_list_gt_length s t hlt).trans ?_
  exact list_map_comap_eq_of_index_eq
    (A := (s.tow_closure_append_def t).obj (s.toscheme_tower.length + 1))
    (F := fun n => t.toscheme_tower.obj n) (fun n => t.boundary n)
    (s.toscheme_tower.length + 1 - s.toscheme_tower.length) 1 (by omega)
    (tow_closure_append_obj_gt_length s t hlt) (pushout_obj_at_source_length_succ s t)

theorem proj_zero_eq_iso_zero_hom : s.pushout_proj_to_target t 0 = (s.tow_closure_append_def t).isoZero.hom := by
  rw [pushout_proj_within_source_length s t (Nat.zero_le _), pushout_iso_zero_hom, s.proj_zero]

private theorem proj_eq_of_index_eq_tower_step_data_construction_2 (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) {i j : ℕ} (h : i = j) :
    d.proj i = eqToHom (congrArg d.toscheme_tower.obj h) ≫ d.proj j := by
  subst h
  simp

theorem proj_succ_eq_map_comp_proj_tower_step_data_construction_2 (i : ℕ) :
    s.pushout_proj_to_target t (i + 1) = (s.tow_closure_append_def t).map i ≫ s.pushout_proj_to_target t i := by
  rcases lt_trichotomy i s.toscheme_tower.length with h | h | h
  · have h1 : i + 1 ≤ s.toscheme_tower.length := by omega
    rw [pushout_proj_within_source_length s t h1, pushout_map_below_source_length s t             h, pushout_proj_within_source_length s t (le_of_lt h),
      s.proj_succ i]
    simp
  · subst h
    have hlt : s.toscheme_tower.length < s.toscheme_tower.length + 1 := by omega
    have hsub : s.toscheme_tower.length + 1 - s.toscheme_tower.length = 1 := by omega
    have hp1 : t.proj 1 = t.toscheme_tower.map 0 ≫ t.proj 0 := t.proj_succ 0
    rw [pushout_proj_beyond_source_length s t hlt, pushout_map_at_source_length s t,
      pushout_proj_within_source_length s t (le_refl s.toscheme_tower.length),
      proj_eq_of_index_eq_tower_step_data_construction_2 t hsub, hp1, t.proj_zero]
    simp
  · have h1 : s.toscheme_tower.length < i + 1 := by omega
    have hsub : i + 1 - s.toscheme_tower.length = (i - s.toscheme_tower.length) + 1 := by omega
    have hp1 : t.proj (i - s.toscheme_tower.length + 1) =
        t.toscheme_tower.map (i - s.toscheme_tower.length) ≫ t.proj (i - s.toscheme_tower.length) :=
      t.proj_succ _
    rw [pushout_proj_beyond_source_length s t h1, pushout_map_beyond_source_length s t             h, pushout_proj_beyond_source_length s t h,
      proj_eq_of_index_eq_tower_step_data_construction_2 t hsub, hp1]
    simp

theorem boundary_zero_eq_comap_iso_zero : s.pushout_ideal_data t 0 = I.comap (s.tow_closure_append_def t).isoZero.hom := by
  rw [pushout_ideal_within_source_length s t (Nat.zero_le _), s.derivation_closed_ideal_is_zero, pushout_iso_zero_hom]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp ..).symm

private theorem list_map_comap_assoc {A B C : Scheme.{u}} (h : A = B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    (L.map (fun D => D.comap g)).map (fun D => D.comap (eqToHom h)) =
      L.map (fun D => D.comap (eqToHom h ≫ g)) := by
  subst h
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem boundary_list_zero_eq_map_comap :
    s.boundary_list t 0 = E.map (fun D => D.comap (s.tow_closure_append_def t).isoZero.hom) := by
  rw [boundary_list_le_length s t (Nat.zero_le _), pushout_iso_zero_hom, s.boundary_zero]
  exact list_map_comap_assoc (tow_closure_append_obj_le_length s t (Nat.zero_le _))
    s.toscheme_tower.isoZero.hom E

theorem center_support_subset (hinv : ideal_sheaf_data_compat_class.{u}) (i : ℕ)
    (hi : i < (s.tow_closure_append_def t).length) :
    (((s.tow_closure_append_def t).center i).support : Set ↥((s.tow_closure_append_def t).obj i)) ⊆
      ideal_sheaf_vanishing_set (s.pushout_ideal_data t i) m := by
  have hi' : i < s.toscheme_tower.length + t.toscheme_tower.length := hi
  have hcomp : ∀ (V W T : Scheme.{u}) (f : V ⟶ W) (g : W ⟶ T) (J : T.IdealSheafData),
      J.comap (f ≫ g) = (J.comap g).comap f := by
    intro V W T f g J
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have key : ∀ (A B : Scheme.{u}) (hAB : A = B) (C K : B.IdealSheafData),
      ((C.support : Set ↥B) ⊆ ideal_sheaf_vanishing_set K m) →
      (((C.comap (eqToHom hAB)).support : Set ↥A) ⊆ ideal_sheaf_vanishing_set (K.comap (eqToHom hAB)) m) := by
    intro A B hAB C K h
    subst hAB
    simpa only [eqToHom_refl, AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
  have h_iso_sheaf : ∀ (A B : Scheme.{u}) (e : A ≅ B) (C : A.IdealSheafData) (K : B.IdealSheafData),
      ((C.support : Set ↥A) ⊆ ideal_sheaf_vanishing_set (K.comap e.hom) m) →
      (((C.comap e.inv).support : Set ↥B) ⊆ ideal_sheaf_vanishing_set K m) := by
    intro A B e C K h
    have hK : (K.comap e.hom).comap e.inv = K := by
      rw [← hcomp, e.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
    have h2 : ideal_sheaf_vanishing_set ((K.comap e.hom).comap e.inv) m
        = ⇑e.inv.base ⁻¹' ideal_sheaf_vanishing_set (K.comap e.hom) m :=
      hinv.smooth_comap_ideal_sheaf_sing_locus_pullback e.symm (K.comap e.hom) m
    rw [hK] at h2
    have hsupp : ((C.comap e.inv).support : Set ↥B) = ⇑e.inv.base ⁻¹' (C.support : Set ↥A) := by
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    rw [hsupp, h2]
    exact Set.preimage_mono h
  rcases lt_trichotomy i s.toscheme_tower.length with h | h | h
  · rw [pushout_center_below_source_length s t h, pushout_ideal_within_source_length s t (le_of_lt h)]
    exact key _ _ (tow_closure_append_obj_le_length s t (le_of_lt h)) (s.toscheme_tower.center i) (s.ideal i)
      (s.h_tower_cond i h)
  · subst h
    have height_of_finite_family_nonneg : 0 < t.toscheme_tower.length := by omega
    have hb := t.h_tower_cond 0 height_of_finite_family_nonneg
    rw [t.derivation_closed_ideal_is_zero] at hb
    have hbase := h_iso_sheaf _ _ t.toscheme_tower.isoZero (t.toscheme_tower.center 0)
      (s.ideal s.toscheme_tower.length) hb
    rw [pushout_center_at_source_length s t,
      pushout_ideal_within_source_length s t (le_refl s.toscheme_tower.length)]
    exact key _ _ (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length))
      ((t.toscheme_tower.center 0).comap t.toscheme_tower.isoZero.inv)
      (s.ideal s.toscheme_tower.length) hbase
  · have hsub : i - s.toscheme_tower.length < t.toscheme_tower.length := by omega
    rw [pushout_center_beyond_source_length s t h, pushout_ideal_beyond_source_length s t h]
    exact key _ _ (tow_closure_append_obj_gt_length s t h)
      (t.toscheme_tower.center (i - s.toscheme_tower.length))
      (t.ideal (i - s.toscheme_tower.length))
      (t.h_tower_cond (i - s.toscheme_tower.length) hsub)

private theorem center_subscheme_smooth (hinv : ideal_sheaf_data_compat_class.{u}) (i : ℕ)
    (hi : i < (s.tow_closure_append_def t).length) :
    AlgebraicGeometry.Smooth
      (((s.tow_closure_append_def t).center i).subschemeι ≫ s.pushout_proj_to_target t i ≫ p) := by
  have hi' : i < s.toscheme_tower.length + t.toscheme_tower.length := hi
  rcases lt_trichotomy i s.toscheme_tower.length with h | h | h
  · rw [pushout_proj_within_source_length s t (le_of_lt h), pushout_center_below_source_length s t h]
    have hA := hinv.scheme_morphism_compat (s.proj i ≫ p)
      (eqToIso (tow_closure_append_obj_le_length s t (le_of_lt h))) (s.toscheme_tower.center i)
      (s.boundary_chart_smooth_morphism i h)
    simpa only [eqToIso.hom, Category.assoc] using hA
  · subst h
    have height_of_finite_family_nonneg : 0 < t.toscheme_tower.length := by omega
    have eval_homogeneous_scaling_integral_nullstellensatz := t.boundary_chart_smooth_morphism 0 height_of_finite_family_nonneg
    rw [t.proj_zero] at eval_homogeneous_scaling_integral_nullstellensatz
    have hT := hinv.scheme_morphism_compat
      (t.toscheme_tower.isoZero.hom ≫ s.proj s.toscheme_tower.length ≫ p)
      t.toscheme_tower.isoZero.symm (t.toscheme_tower.center 0) eval_homogeneous_scaling_integral_nullstellensatz
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at hT
    rw [pushout_proj_within_source_length s t (le_refl s.toscheme_tower.length), pushout_center_at_source_length s t]
    have hB := hinv.scheme_morphism_compat (s.proj s.toscheme_tower.length ≫ p)
      (eqToIso (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length)))
      ((t.toscheme_tower.center 0).comap t.toscheme_tower.isoZero.inv) hT
    simpa only [eqToIso.hom, Category.assoc] using hB
  · rw [pushout_proj_beyond_source_length s t h, pushout_center_beyond_source_length s t h]
    have hC := hinv.scheme_morphism_compat
      (t.proj (i - s.toscheme_tower.length) ≫ s.proj s.toscheme_tower.length ≫ p)
      (eqToIso (tow_closure_append_obj_gt_length s t h))
      (t.toscheme_tower.center (i - s.toscheme_tower.length))
      (t.boundary_chart_smooth_morphism (i - s.toscheme_tower.length) (by omega))
    simpa only [eqToIso.hom, Category.assoc] using hC

private theorem comap_comap_iso_inv {A B : Scheme.{u}} (e : A ≅ B)
    (D : B.IdealSheafData) : (D.comap e.hom).comap e.inv = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem comap_comap_iso_inverse {A B : Scheme.{u}} (e : A ≅ B)
    (F : List B.IdealSheafData) :
    ((F.map fun D => D.comap e.hom).map fun D => D.comap e.inv) = F := by
  induction F with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons, ih, comap_comap_iso_inv]

private theorem transport_eq_to_hom_preserves_property {K : Type u} [Field K] {A B : Scheme.{u}}
    (h : A = B) (q : B ⟶ Spec (CommRingCat.of K)) (Z : B.IdealSheafData)
    (F : List B.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart q Z F) :
    locally_generated_by_chart (eqToHom h ≫ q) (Z.comap (eqToHom h))
      (F.map fun D => D.comap (eqToHom h)) := by
  subst h
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using morphism_evaluation_at_points

private theorem iso_pullback_property {K : Type u} [Field K] {A B : Scheme.{u}}
    (hinv : ideal_sheaf_data_compat_class.{u}) (e : A ≅ B) (q : B ⟶ Spec (CommRingCat.of K))
    (Z : A.IdealSheafData) (F : List B.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart (e.hom ≫ q) Z (F.map fun D => D.comap e.hom)) :
    locally_generated_by_chart q (Z.comap e.inv) F := by
  have h2 := hinv.smooth_pullback_membership_relation (e.hom ≫ q) e.symm Z (F.map fun D => D.comap e.hom) morphism_evaluation_at_points
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, comap_comap_iso_inverse e F] at h2
  exact h2

private theorem boundary_satisfies_property (hinv : ideal_sheaf_data_compat_class.{u}) (i : ℕ)
    (hi : i < (s.tow_closure_append_def t).length) :
    locally_generated_by_chart (s.pushout_proj_to_target t i ≫ p) ((s.tow_closure_append_def t).center i)
      (s.boundary_list t i) := by
  have hlen : i < s.toscheme_tower.length + t.toscheme_tower.length := hi
  rcases lt_trichotomy i s.toscheme_tower.length with h | h | h
  · rw [pushout_proj_within_source_length s t (le_of_lt h), pushout_center_below_source_length s t h,
      boundary_list_le_length s t (le_of_lt h)]
    simp only [Category.assoc]
    exact transport_eq_to_hom_preserves_property (tow_closure_append_obj_le_length s t (le_of_lt h)) (s.proj i ≫ p)
      (s.toscheme_tower.center i) (s.boundary i) (s.boundary_chart_satisfies_condition i h)
  · subst h
    have ht : 0 < t.toscheme_tower.length := by omega
    have H0 := t.boundary_chart_satisfies_condition 0 ht
    rw [t.proj_zero, t.boundary_zero] at H0
    have H1 := iso_pullback_property hinv t.toscheme_tower.isoZero
      (s.proj s.toscheme_tower.length ≫ p) (t.toscheme_tower.center 0)
      (s.boundary s.toscheme_tower.length) H0
    rw [pushout_proj_within_source_length s t (le_refl s.toscheme_tower.length), pushout_center_at_source_length s t,
      boundary_list_le_length s t (le_refl s.toscheme_tower.length)]
    simp only [Category.assoc]
    exact transport_eq_to_hom_preserves_property
      (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length))
      (s.proj s.toscheme_tower.length ≫ p)
      ((t.toscheme_tower.center 0).comap t.toscheme_tower.isoZero.inv)
      (s.boundary s.toscheme_tower.length) H1
  · have hsub : i - s.toscheme_tower.length < t.toscheme_tower.length := by omega
    rw [pushout_proj_beyond_source_length s t h, pushout_center_beyond_source_length s t h, boundary_list_gt_length                      s t h]
    simp only [Category.assoc]
    exact transport_eq_to_hom_preserves_property (tow_closure_append_obj_gt_length s t h)
      (t.proj (i - s.toscheme_tower.length) ≫ s.proj s.toscheme_tower.length ≫ p)
      (t.toscheme_tower.center (i - s.toscheme_tower.length))
      (t.boundary (i - s.toscheme_tower.length))
      (t.boundary_chart_satisfies_condition (i - s.toscheme_tower.length) hsub)

private theorem comap_comap_iso_roundtrip {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem transport_power_relation_eq {A A' B B' : Scheme.{u}} (eA : A = A')
    (eB : B = B') (g : A' ⟶ B') (Z J : B'.IdealSheafData) (J' : A'.IdealSheafData) (n : ℕ)
    (h : ideal_sheaf_data_comap g Z ^ n * J' = J.comap g) :
    ideal_sheaf_data_comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) (Z.comap (eqToHom eB)) ^ n *
        J'.comap (eqToHom eA) =
      (J.comap (eqToHom eB)).comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) := by
  subst eA
  subst eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  exact h

theorem tower_ideal_power_comap (ideal_sheaf_data_6 : ideal_sheaf_data_compat_class.{u}) (i : ℕ)
    (hi : i < (s.tow_closure_append_def t).length) :
    ideal_sheaf_data_comap ((s.tow_closure_append_def t).map i) ((s.tow_closure_append_def t).center i) ^ m *
        s.pushout_ideal_data t (i + 1) =
      (s.pushout_ideal_data t i).comap ((s.tow_closure_append_def t).map i) := by
  have hi' : i < s.toscheme_tower.length + t.toscheme_tower.length := hi
  rcases lt_trichotomy i s.toscheme_tower.length with h | h | h
  · have h1 : i + 1 ≤ s.toscheme_tower.length := h
    rw [pushout_map_below_source_length s t h, pushout_center_below_source_length s t h, pushout_ideal_within_source_length s t h1,
      pushout_ideal_within_source_length s t (le_of_lt h)]
    exact transport_power_relation_eq (tow_closure_append_obj_succ_le_length s t h)
      (tow_closure_append_obj_le_length s t (le_of_lt h)) (s.toscheme_tower.map i) (s.toscheme_tower.center i)
      (s.ideal i) (s.ideal (i + 1)) m (s.tower_index_bound i h)
  · subst h
    have height_of_finite_family_nonneg : 0 < t.toscheme_tower.length := by omega
    have construction_bound : ideal_sheaf_data_comap (t.toscheme_tower.map 0 ≫ t.toscheme_tower.isoZero.hom)
        ((t.toscheme_tower.center 0).comap t.toscheme_tower.isoZero.inv) ^ m * t.ideal 1 =
        (s.ideal s.toscheme_tower.length).comap
          (t.toscheme_tower.map 0 ≫ t.toscheme_tower.isoZero.hom) := by
      rw [ideal_sheaf_data_comap_eq,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        comap_comap_iso_roundtrip t.toscheme_tower.isoZero (t.toscheme_tower.center 0),
        ← t.derivation_closed_ideal_is_zero]
      simpa only [ideal_sheaf_data_comap_eq, zero_add] using t.tower_index_bound 0 height_of_finite_family_nonneg
    rw [pushout_map_at_source_length s t, pushout_center_at_source_length s t,
      boundary_succ_eq_comap s t, pushout_ideal_within_source_length s t (le_refl s.toscheme_tower.length),
      ← Category.assoc (t.toscheme_tower.map 0) t.toscheme_tower.isoZero.hom]
    exact transport_power_relation_eq (pushout_obj_at_source_length_succ s t)
      (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length))
      (t.toscheme_tower.map 0 ≫ t.toscheme_tower.isoZero.hom)
      ((t.toscheme_tower.center 0).comap t.toscheme_tower.isoZero.inv)
      (s.ideal s.toscheme_tower.length) (t.ideal 1) m construction_bound
  · have h1 : s.toscheme_tower.length < i + 1 := by omega
    have hsub : i - s.toscheme_tower.length < t.toscheme_tower.length := by omega
    have hidx : s.pushout_ideal_data t (i + 1) =
        (t.ideal (i - s.toscheme_tower.length + 1)).comap
          (eqToHom (pushout_obj_beyond_source_length s t h))             := by
      rw [pushout_ideal_beyond_source_length s t h1]
      exact comap_eq_of_index_eq_tower_step_data_construction (fun n => t.toscheme_tower.obj   n)
        (fun n => t.ideal n) (by omega) (tow_closure_append_obj_gt_length s t h1)
        (pushout_obj_beyond_source_length s t h)
    rw [pushout_map_beyond_source_length s t h, pushout_center_beyond_source_length                  s t h, hidx, pushout_ideal_beyond_source_length s t h]
    exact transport_power_relation_eq (pushout_obj_beyond_source_length                      s t h)
      (tow_closure_append_obj_gt_length s t h)
      (t.toscheme_tower.map (i - s.toscheme_tower.length))
      (t.toscheme_tower.center (i - s.toscheme_tower.length))
      (t.ideal (i - s.toscheme_tower.length))
      (t.ideal (i - s.toscheme_tower.length + 1)) m
      (t.tower_index_bound (i - s.toscheme_tower.length) hsub)

private theorem transport_list_decomposition_eq {A A' B B' : Scheme.{u}}
    (hA : A = A') (hB : B = B') (f : A' ⟶ B') (Z : B'.IdealSheafData)
    (is_minimal_regular_neg : List B'.IdealSheafData) (list_a_prime : List A'.IdealSheafData)
    (hL : list_a_prime = is_minimal_regular_neg.map (ideal_sheaf_data_ker_of_morphism f Z) ++ [ideal_sheaf_data_comap f Z]) :
    list_a_prime.map (fun D => D.comap (eqToHom hA)) =
      (is_minimal_regular_neg.map (fun D => D.comap (eqToHom hB))).map
          (ideal_sheaf_data_ker_of_morphism (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))) ++
        [ideal_sheaf_data_comap (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))] := by
  subst hA
  subst hB
  subst hL
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem iso_list_decomposition_rewrite (hinv : ideal_sheaf_data_compat_class.{u}) {A B C : Scheme.{u}}
    (f : A ⟶ B) (e : B ≅ C) (Z : B.IdealSheafData) (is_minimal_regular_neg : List C.IdealSheafData)
    (list_a_prime : List A.IdealSheafData)
    (complexification_tensor_lift_2 : list_a_prime = (is_minimal_regular_neg.map (fun D => D.comap e.hom)).map (ideal_sheaf_data_ker_of_morphism f Z) ++
      [ideal_sheaf_data_comap f Z]) :
    list_a_prime = is_minimal_regular_neg.map (ideal_sheaf_data_ker_of_morphism (f ≫ e.hom) (Z.comap e.inv)) ++
      [ideal_sheaf_data_comap (f ≫ e.hom) (Z.comap e.inv)] := by
  have morphism_evaluation_at_points : (Z.comap e.inv).comap e.hom = Z := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have h_sum_elim_eq : (ideal_sheaf_data_ker_of_morphism f Z) ∘ (fun D : C.IdealSheafData => D.comap e.hom) =
      ideal_sheaf_data_ker_of_morphism (f ≫ e.hom) (Z.comap e.inv) := by
    funext D
    show ideal_sheaf_data_ker_of_morphism f Z (D.comap e.hom) =
      ideal_sheaf_data_ker_of_morphism (f ≫ e.hom) (Z.comap e.inv) D
    rw [hinv.iso_compat f e (Z.comap e.inv) D, morphism_evaluation_at_points]
  have h_extra_49 : ideal_sheaf_data_comap (f ≫ e.hom) (Z.comap e.inv) = ideal_sheaf_data_comap f Z := by
    rw [ideal_sheaf_data_comap_eq, ideal_sheaf_data_comap_eq,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, morphism_evaluation_at_points]
  rw [complexification_tensor_lift_2, List.map_map, h_sum_elim_eq, h_extra_49]

private theorem boundary_recursive_decomposition (hinv : ideal_sheaf_data_compat_class.{u}) (i : ℕ)
    (hi : i < (s.tow_closure_append_def t).length) :
    s.boundary_list t (i + 1) =
      (s.boundary_list t i).map
          (ideal_sheaf_data_ker_of_morphism ((s.tow_closure_append_def t).map i) ((s.tow_closure_append_def t).center i)) ++
        [ideal_sheaf_data_comap ((s.tow_closure_append_def t).map i) ((s.tow_closure_append_def t).center i)] := by
  have hi' : i < s.toscheme_tower.length + t.toscheme_tower.length := hi
  rcases lt_trichotomy i s.toscheme_tower.length with h | h | h
  · have h1 : i + 1 ≤ s.toscheme_tower.length := by omega
    rw [boundary_list_le_length s t h1, boundary_list_le_length                 s t (le_of_lt h),
      pushout_map_below_source_length s t h, pushout_center_below_source_length                    s t h]
    exact transport_list_decomposition_eq (tow_closure_append_obj_succ_le_length                      s t h)
      (tow_closure_append_obj_le_length s t (le_of_lt h)) (s.toscheme_tower.map i) (s.toscheme_tower.center i)
      (s.boundary i) (s.boundary (i + 1)) (s.h_tower i h)
  · subst h
    have height_of_finite_family_nonneg : 0 < t.toscheme_tower.length := by omega
    have hbs : t.boundary 1 =
        (t.boundary 0).map
            (ideal_sheaf_data_ker_of_morphism (t.toscheme_tower.map 0) (t.toscheme_tower.center 0)) ++
          [ideal_sheaf_data_comap (t.toscheme_tower.map 0) (t.toscheme_tower.center 0)] :=
      t.h_tower 0 height_of_finite_family_nonneg
    have complexification_tensor_lift_2 : t.boundary 1 =
        ((s.boundary s.toscheme_tower.length).map
            (fun D => D.comap t.toscheme_tower.isoZero.hom)).map
            (ideal_sheaf_data_ker_of_morphism (t.toscheme_tower.map 0) (t.toscheme_tower.center 0)) ++
          [ideal_sheaf_data_comap (t.toscheme_tower.map 0) (t.toscheme_tower.center 0)] := by
      rw [hbs, t.boundary_zero]
    have hb1 := iso_list_decomposition_rewrite hinv (t.toscheme_tower.map 0) t.toscheme_tower.isoZero
      (t.toscheme_tower.center 0) (s.boundary s.toscheme_tower.length) (t.boundary 1) complexification_tensor_lift_2
    rw [boundary_list_succ_eq_map s t,
      boundary_list_le_length s t (le_refl s.toscheme_tower.length),
      pushout_map_at_source_length s t, pushout_center_at_source_length s t,
      ← Category.assoc (t.toscheme_tower.map 0) t.toscheme_tower.isoZero.hom]
    exact transport_list_decomposition_eq (pushout_obj_at_source_length_succ s t)
      (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length))
      (t.toscheme_tower.map 0 ≫ t.toscheme_tower.isoZero.hom)
      ((t.toscheme_tower.center 0).comap t.toscheme_tower.isoZero.inv)
      (s.boundary s.toscheme_tower.length) (t.boundary 1) hb1
  · have hlt : i - s.toscheme_tower.length < t.toscheme_tower.length := by omega
    have hsucc : s.toscheme_tower.length < i + 1 := by omega
    have hidx : i + 1 - s.toscheme_tower.length = i - s.toscheme_tower.length + 1 := by omega
    rw [boundary_list_gt_length s t hsucc, boundary_list_gt_length s t h,
      pushout_map_beyond_source_length s t h, pushout_center_beyond_source_length s t h,
      list_map_comap_eq_of_index_eq (A := (s.tow_closure_append_def t).obj (i + 1))
        (F := t.toscheme_tower.obj) t.boundary
        (i + 1 - s.toscheme_tower.length) (i - s.toscheme_tower.length + 1) hidx
        (tow_closure_append_obj_gt_length s t hsucc) (pushout_obj_beyond_source_length s t h)]
    exact transport_list_decomposition_eq (pushout_obj_beyond_source_length s                                      t h)
      (tow_closure_append_obj_gt_length s t h) (t.toscheme_tower.map (i - s.toscheme_tower.length))
      (t.toscheme_tower.center (i - s.toscheme_tower.length))
      (t.boundary (i - s.toscheme_tower.length))
      (t.boundary (i - s.toscheme_tower.length + 1))
      (t.h_tower (i - s.toscheme_tower.length) hlt)

def build_combined_tower (hinv : ideal_sheaf_data_compat_class.{u}) : deformation_data_ideal_sheaf_smooth_resolution p I m E where
  toscheme_tower := s.tow_closure_append_def t
  proj := s.pushout_proj_to_target t
  proj_zero := proj_zero_eq_iso_zero_hom s t
  proj_succ := proj_succ_eq_map_comp_proj_tower_step_data_construction_2 s t
  ideal := s.pushout_ideal_data t
  boundary := s.boundary_list t
  derivation_closed_ideal_is_zero := boundary_zero_eq_comap_iso_zero s t
  boundary_zero := boundary_list_zero_eq_map_comap s t
  h_tower_cond := fun i hi => center_support_subset s t hinv i hi
  boundary_chart_smooth_morphism := fun i hi => center_subscheme_smooth s t hinv i hi
  boundary_chart_satisfies_condition := fun i hi => boundary_satisfies_property s t hinv i hi
  tower_index_bound := fun i hi => tower_ideal_power_comap s t hinv i hi
  h_tower := fun i hi => boundary_recursive_decomposition s t hinv i hi

@[simp]
theorem combined_tower_tower_list_eq (hinv : ideal_sheaf_data_compat_class.{u}) :
    (s.build_combined_tower t hinv).toscheme_tower = s.tow_closure_append_def t := rfl

@[simp]
theorem concat_length_eq (hinv : ideal_sheaf_data_compat_class.{u}) :
    (s.build_combined_tower t hinv).toscheme_tower.length =
      s.toscheme_tower.length + t.toscheme_tower.length := rfl

@[simp]
theorem combined_tower_length (hinv : ideal_sheaf_data_compat_class.{u}) :
    (s.build_combined_tower t hinv).to_ideal_sheaf_data.toblowup_sequence.length =
      s.toscheme_tower.length + t.toscheme_tower.length := rfl

theorem combined_tower_proj_eq (hinv : ideal_sheaf_data_compat_class.{u}) (i : ℕ) :
    (s.build_combined_tower t hinv).proj i = s.pushout_proj_to_target t i := rfl

theorem combined_tower_ideal_eq (hinv : ideal_sheaf_data_compat_class.{u}) (i : ℕ) :
    (s.build_combined_tower t hinv).ideal i = s.pushout_ideal_data t i := rfl

theorem boundary_of_glitching (hinv : ideal_sheaf_data_compat_class.{u}) (i : ℕ) :
    (s.build_combined_tower t hinv).boundary i = s.boundary_list t i := rfl

theorem concat_obj_leq_length (hinv : ideal_sheaf_data_compat_class.{u}) {i : ℕ} (h : i ≤ s.toscheme_tower.length) :
    (s.build_combined_tower t hinv).toscheme_tower.obj i = s.toscheme_tower.obj i :=
  tow_closure_append_obj_le_length s t h

theorem concat_obj_gt_length (hinv : ideal_sheaf_data_compat_class.{u}) {i : ℕ} (h : s.toscheme_tower.length < i) :
    (s.build_combined_tower t hinv).toscheme_tower.obj i =
      t.toscheme_tower.obj (i - s.toscheme_tower.length) :=
  tow_closure_append_obj_gt_length s t h

theorem concat_obj_last (hinv : ideal_sheaf_data_compat_class.{u}) (h : 0 < t.toscheme_tower.length) :
    (s.build_combined_tower t hinv).toscheme_tower.obj
        (s.toscheme_tower.length + t.toscheme_tower.length) =
      t.toscheme_tower.obj t.toscheme_tower.length :=
  pushout_obj_at_combined_length s t h

theorem ideal_at_boundary_index (hinv : ideal_sheaf_data_compat_class.{u}) (h : 0 < t.toscheme_tower.length) :
    (s.build_combined_tower t hinv).ideal (s.toscheme_tower.length + t.toscheme_tower.length) =
      (t.ideal t.toscheme_tower.length).comap (eqToHom (pushout_obj_at_combined_length s t h)) := by
  have hgt : s.toscheme_tower.length < s.toscheme_tower.length + t.toscheme_tower.length := by omega
  have key : s.pushout_ideal_data t (s.toscheme_tower.length + t.toscheme_tower.length) =
      (t.ideal t.toscheme_tower.length).comap (eqToHom (pushout_obj_at_combined_length s t h)) := by
    rw [pushout_ideal_beyond_source_length s t hgt]
    exact comap_eq_of_index_eq_tower_step_data_construction (fun n => t.toscheme_tower.obj n)
      (fun n => t.ideal n) (by omega) (tow_closure_append_obj_gt_length s t hgt)
      (pushout_obj_at_combined_length s t h)
  exact key

theorem boundary_at_boundary_index (hinv : ideal_sheaf_data_compat_class.{u}) (h : 0 < t.toscheme_tower.length) :
    (s.build_combined_tower t hinv).boundary (s.toscheme_tower.length + t.toscheme_tower.length) =
      (t.boundary t.toscheme_tower.length).map
        (fun D => D.comap (eqToHom (pushout_obj_at_combined_length s t h))) := by
  have hgt : s.toscheme_tower.length < s.toscheme_tower.length + t.toscheme_tower.length := by omega
  show s.boundary_list t (s.toscheme_tower.length + t.toscheme_tower.length) =
      (t.boundary t.toscheme_tower.length).map
        (fun D => D.comap (eqToHom (pushout_obj_at_combined_length s t h)))
  refine (boundary_list_gt_length s t hgt).trans ?_
  exact list_map_comap_eq_of_index_eq
    (A := (s.tow_closure_append_def t).obj (s.toscheme_tower.length + t.toscheme_tower.length))
    (F := fun n => t.toscheme_tower.obj n) (fun n => t.boundary n)
    (s.toscheme_tower.length + t.toscheme_tower.length - s.toscheme_tower.length)
    t.toscheme_tower.length (by omega)
    (tow_closure_append_obj_gt_length s t hgt) (pushout_obj_at_combined_length s t h)

end deformation_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end

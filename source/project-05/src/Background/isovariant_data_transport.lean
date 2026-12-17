import Mathlib
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure isov_data_structure (k : Type u) [Field k] where
  ratio_preimage_under_embedding : Scheme.{u}
  ideal : ratio_preimage_under_embedding.IdealSheafData
  boundary : List ratio_preimage_under_embedding.IdealSheafData
  stratum_inclusion : ratio_preimage_under_embedding ⟶ Spec (CommRingCat.of k)
  center : ratio_preimage_under_embedding.IdealSheafData

private theorem ideal_comap_iso_inv_id {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
  simp

namespace isov_data_structure

variable {k : Type u} [Field k]

def image_indices (D : isov_data_structure k) {A : Scheme.{u}} (e : A ≅ D.ratio_preimage_under_embedding) : isov_data_structure k where
  ratio_preimage_under_embedding := A
  ideal := D.ideal.comap e.hom
  boundary := D.boundary.map (fun J => J.comap e.hom)
  stratum_inclusion := e.hom ≫ D.stratum_inclusion
  center := D.center.comap e.hom

@[simp]
theorem transport_scheme_eq (D : isov_data_structure k) {A : Scheme.{u}} (e : A ≅ D.ratio_preimage_under_embedding) :
    (D.image_indices e).ratio_preimage_under_embedding = A := rfl

@[simp]
theorem transport_ideal_eq (D : isov_data_structure k) {A : Scheme.{u}} (e : A ≅ D.ratio_preimage_under_embedding) :
    (D.image_indices e).ideal = D.ideal.comap e.hom := rfl

@[simp]
theorem transport_boundary_eq (D : isov_data_structure k) {A : Scheme.{u}} (e : A ≅ D.ratio_preimage_under_embedding) :
    (D.image_indices e).boundary = D.boundary.map (fun J => J.comap e.hom) := rfl

@[simp]
theorem transport_structure_map_eq (D : isov_data_structure k) {A : Scheme.{u}} (e : A ≅ D.ratio_preimage_under_embedding) :
    (D.image_indices e).stratum_inclusion = e.hom ≫ D.stratum_inclusion := rfl

@[simp]
theorem transport_center_eq (D : isov_data_structure k) {A : Scheme.{u}} (e : A ≅ D.ratio_preimage_under_embedding) :
    (D.image_indices e).center = D.center.comap e.hom := rfl

private theorem isov_data_eq_of_fields_eq {K : Type u} [Field K] (A : Scheme.{u})
    (I I' : A.IdealSheafData) (B B' : List A.IdealSheafData)
    (f f' : A ⟶ Spec (CommRingCat.of K)) (C C' : A.IdealSheafData)
    (h1 : I = I') (h2 : B = B') (h3 : f = f') (h4 : C = C') :
    (isov_data_structure.mk A I B f C : isov_data_structure K) = isov_data_structure.mk A I' B' f' C' := by
  subst h1
  subst h2
  subst h3
  subst h4
  rfl

theorem transport_reflexive (D : isov_data_structure k) : D.image_indices (Iso.refl D.ratio_preimage_under_embedding) = D := by
  obtain ⟨A, I, B, f, C⟩ := D
  have h1 : I.comap (𝟙 A) = I := by simp
  have h2 : B.map (fun J => J.comap (𝟙 A)) = B := by simp
  have h3 : 𝟙 A ≫ f = f := Category.id_comp f
  have h4 : C.comap (𝟙 A) = C := by simp
  exact isov_data_eq_of_fields_eq _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

end isov_data_structure

def transport_invariant {k : Type u} [Field k] (P : isov_data_structure.{u} k → Prop) : Prop :=
  ∀ (D : isov_data_structure.{u} k) (A : Scheme.{u}) (e : A ≅ D.ratio_preimage_under_embedding), P D → P (D.image_indices e)

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def tower_step_to_data (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) : isov_data_structure.{u} k where
  ratio_preimage_under_embedding := s.toscheme_tower.obj i
  ideal := s.ideal i
  boundary := s.boundary i
  stratum_inclusion := s.proj i ≫ p
  center := s.toscheme_tower.center i

@[simp]
theorem tower_step_to_data_obj (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    (s.tower_step_to_data i).ratio_preimage_under_embedding = s.toscheme_tower.obj i := rfl

@[simp]
theorem tower_step_to_data_ideal (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    (s.tower_step_to_data i).ideal = s.ideal i := rfl

@[simp]
theorem tower_step_to_data_boundary (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    (s.tower_step_to_data i).boundary = s.boundary i := rfl

@[simp]
theorem tower_step_to_data_morphism (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    (s.tower_step_to_data i).stratum_inclusion = s.proj i ≫ p := rfl

@[simp]
theorem tower_step_to_data_center (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    (s.tower_step_to_data i).center = s.toscheme_tower.center i := rfl

private theorem transport_eq_of_index_eq {K : Type u} [Field K] {Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of K)} {J : Y.IdealSheafData} {n : ℕ}
    {F : List Y.IdealSheafData} (d : deformation_data_ideal_sheaf_smooth_resolution q J n F) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (h1 : Z = d.toscheme_tower.obj a) (h2 : Z = d.toscheme_tower.obj b) :
    (d.tower_step_to_data a).image_indices (eqToIso h1) = (d.tower_step_to_data b).image_indices (eqToIso h2) := by
  subst hab
  rfl

variable (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
  (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.toscheme_tower.length ≫ p) (s.ideal s.toscheme_tower.length) m
    (s.boundary s.toscheme_tower.length))

theorem concat_step_before_boundary (hinv : ideal_sheaf_data_compat_class.{u}) {i : ℕ} (h : i < s.toscheme_tower.length) :
    (s.build_combined_tower t hinv).tower_step_to_data i =
      (s.tower_step_to_data i).image_indices (eqToIso (tow_closure_append_obj_le_length s t (le_of_lt h))) := by
  have hle : i ≤ s.toscheme_tower.length := le_of_lt h
  have h1 : s.pushout_ideal_data t i =
      (s.ideal i).comap (eqToHom (tow_closure_append_obj_le_length s t hle)) :=
    pushout_ideal_within_source_length s t hle
  have h2 : s.boundary_list t i =
      (s.boundary i).map (fun J => J.comap (eqToHom (tow_closure_append_obj_le_length s t hle))) :=
    boundary_list_le_length s t hle
  have h3 : s.pushout_proj_to_target t i ≫ p =
      eqToHom (tow_closure_append_obj_le_length s t hle) ≫ (s.proj i ≫ p) := by
    rw [pushout_proj_within_source_length s t hle, Category.assoc]
  have h4 : (s.tow_closure_append_def t).center i =
      (s.toscheme_tower.center i).comap (eqToHom (tow_closure_append_obj_le_length s t hle)) :=
    pushout_center_below_source_length s t h
  exact isov_data_structure.isov_data_eq_of_fields_eq _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem concat_step_at_boundary (hinv : ideal_sheaf_data_compat_class.{u}) :
    (s.build_combined_tower t hinv).tower_step_to_data s.toscheme_tower.length =
      ((t.tower_step_to_data 0).image_indices t.toscheme_tower.isoZero.symm).image_indices
        (eqToIso (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length))) := by
  have h1 : s.pushout_ideal_data t s.toscheme_tower.length =
      ((t.ideal 0).comap t.toscheme_tower.isoZero.inv).comap
        (eqToHom (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length))) := by
    rw [pushout_ideal_within_source_length s t (le_refl s.toscheme_tower.length), t.derivation_closed_ideal_is_zero, ideal_comap_iso_inv_id]
  have h2 : s.boundary_list t s.toscheme_tower.length =
      ((t.boundary 0).map (fun J => J.comap t.toscheme_tower.isoZero.inv)).map
        (fun J => J.comap (eqToHom (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length)))) := by
    rw [boundary_list_le_length s t (le_refl s.toscheme_tower.length), t.boundary_zero]
    simp only [List.map_map, Function.comp_def, ideal_comap_iso_inv_id]
  have h3 : s.pushout_proj_to_target t s.toscheme_tower.length ≫ p =
      eqToHom (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length)) ≫
        (t.toscheme_tower.isoZero.inv ≫
          (t.proj 0 ≫ (s.proj s.toscheme_tower.length ≫ p))) := by
    rw [pushout_proj_within_source_length s t (le_refl s.toscheme_tower.length), t.proj_zero]
    simp
  have h4 : (s.tow_closure_append_def t).center s.toscheme_tower.length =
      ((t.toscheme_tower.center 0).comap t.toscheme_tower.isoZero.inv).comap
        (eqToHom (tow_closure_append_obj_le_length s t (le_refl s.toscheme_tower.length))) :=
    pushout_center_at_source_length s t
  exact isov_data_structure.isov_data_eq_of_fields_eq _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem concat_step_after_boundary (hinv : ideal_sheaf_data_compat_class.{u}) {i : ℕ} (h : s.toscheme_tower.length < i) :
    (s.build_combined_tower t hinv).tower_step_to_data i =
      (t.tower_step_to_data (i - s.toscheme_tower.length)).image_indices
        (eqToIso (tow_closure_append_obj_gt_length s t h)) := by
  have h1 : s.pushout_ideal_data t i =
      (t.ideal (i - s.toscheme_tower.length)).comap (eqToHom (tow_closure_append_obj_gt_length s t h)) :=
    pushout_ideal_beyond_source_length s t h
  have h2 : s.boundary_list t i =
      (t.boundary (i - s.toscheme_tower.length)).map
        (fun J => J.comap (eqToHom (tow_closure_append_obj_gt_length s t h))) :=
    boundary_list_gt_length s t h
  have h3 : s.pushout_proj_to_target t i ≫ p =
      eqToHom (tow_closure_append_obj_gt_length s t h) ≫
        (t.proj (i - s.toscheme_tower.length) ≫ (s.proj s.toscheme_tower.length ≫ p)) := by
    rw [pushout_proj_beyond_source_length s t h]
    simp only [Category.assoc]
  have h4 : (s.tow_closure_append_def t).center i =
      (t.toscheme_tower.center (i - s.toscheme_tower.length)).comap
        (eqToHom (tow_closure_append_obj_gt_length s t h)) :=
    pushout_center_beyond_source_length s t h
  exact isov_data_structure.isov_data_eq_of_fields_eq _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem concat_step_at_end (hinv : ideal_sheaf_data_compat_class.{u}) (h : 0 < t.toscheme_tower.length) :
    (s.build_combined_tower t hinv).tower_step_to_data ((s.build_combined_tower t hinv).toscheme_tower.length) =
      (t.tower_step_to_data t.toscheme_tower.length).image_indices
        (eqToIso (pushout_obj_at_combined_length s t h)) := by
  have hgt : s.toscheme_tower.length < s.toscheme_tower.length + t.toscheme_tower.length := by omega
  have key : (s.build_combined_tower t hinv).tower_step_to_data (s.toscheme_tower.length + t.toscheme_tower.length) =
      (t.tower_step_to_data t.toscheme_tower.length).image_indices
        (eqToIso (pushout_obj_at_combined_length s t h)) := by
    rw [concat_step_after_boundary s t hinv hgt]
    exact transport_eq_of_index_eq t (by omega) _ _
  exact key

theorem concat_preserves_transport_invariant (hinv : ideal_sheaf_data_compat_class.{u}) (P : isov_data_structure.{u} k → Prop)
    (hP : transport_invariant P)
    (hs : ∀ i < s.toscheme_tower.length, P (s.tower_step_to_data i))
    (ht : ∀ i < t.toscheme_tower.length, P (t.tower_step_to_data i))
    (i : ℕ) (hi : i < (s.build_combined_tower t hinv).toscheme_tower.length) :
    P ((s.build_combined_tower t hinv).tower_step_to_data i) := by
  have hN : i < s.toscheme_tower.length + t.toscheme_tower.length := hi
  rcases lt_trichotomy i s.toscheme_tower.length with hlt | heq | hgt
  · rw [concat_step_before_boundary s t hinv hlt]
    exact hP (s.tower_step_to_data i) _ _ (hs i hlt)
  · subst heq
    rw [concat_step_at_boundary s t hinv]
    exact hP _ _ _ (hP (t.tower_step_to_data 0) _ _ (ht 0 (by omega)))
  · rw [concat_step_after_boundary s t hinv hgt]
    exact hP (t.tower_step_to_data (i - s.toscheme_tower.length)) _ _
      (ht (i - s.toscheme_tower.length) (by omega))

end deformation_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end

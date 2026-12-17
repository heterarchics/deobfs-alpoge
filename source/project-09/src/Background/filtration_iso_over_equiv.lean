import Mathlib
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.scheme_tower_limits
import Background.closed_immersion_pullback
import Background.diagram_iso_extension
import Background.ideal_sheaf_pullback_tower
import Background.tower_morphism_descent
import Background.scheme_tower_projection
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem comap_top_ideal_sheaf_is_top {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    ideal_sheaf_data_ker_of_morphism f Z ⊤ = ⊤ := by
  have h := comap_ideal_le_ideal_sheaf_map f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ ideal_sheaf_data_ker_of_morphism f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem scheme_tower.filtration_obj_top_is_top {X : Scheme.{u}} (d : scheme_tower X) (i : ℕ) :
    d.image_indices i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [scheme_tower.pullback_ideal_sheaf_data_zero]
      simp
  | succ i ih =>
      rw [scheme_tower.pullback_ideal_sheaf_data_succ, ih, comap_top_ideal_sheaf_is_top]

structure scheme_tower.filtration_iso {X : Scheme.{u}} (s₁ s₂ : scheme_tower X) where
  iso : ∀ i : ℕ, i ≤ s₁.length → (s₁.obj i ≅ s₂.obj i)
  length_eq : s₁.length = s₂.length
  iso_zero_compat_3 : (iso 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom
  h_filtration_index : ∀ (i : ℕ) (hi : i < s₁.length),
    (iso (i + 1) hi).hom ≫ s₂.map i = s₁.map i ≫ (iso i hi.le).hom
  filtration_iso_2 : ∀ (i : ℕ) (hi : i < s₁.length),
    (s₂.center i).comap (iso i hi.le).hom = s₁.center i

def scheme_tower.filtration_iso.seq_top_iso_pullback {X : Scheme.{u}} {s₁ s₂ : scheme_tower X} (e : s₁.filtration_iso s₂) :
    s₁.obj s₁.length ≅ s₂.obj s₂.length :=
  e.iso s₁.length le_rfl ≪≫ eqToIso (congrArg s₂.obj e.length_eq)

private theorem center_comap_refl_eq_self {X : Scheme.{u}} (s : scheme_tower X) (i : ℕ) :
    (s.center i).comap (Iso.refl (s.obj i)).hom = s.center i := by
  rw [Iso.refl_hom]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

def scheme_tower.filtration_refl_iso {X : Scheme.{u}} (s : scheme_tower X) : s.filtration_iso s where
  iso := fun i _ => Iso.refl (s.obj i)
  length_eq := rfl
  iso_zero_compat_3 := by rw [Iso.refl_hom, Category.id_comp]
  h_filtration_index := fun i _ => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  filtration_iso_2 := fun i _ => center_comap_refl_eq_self s i

structure scheme_tower.filtration_iso_over_equiv {Y₁ Y₂ : Scheme.{u}} (φ : Y₁ ≅ Y₂)
    (t₁ : scheme_tower Y₁) (t₂ : scheme_tower Y₂) where
  iso : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i)
  length_eq : t₁.length = t₂.length
  iso_zero_compat_3 : (iso 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom ≫ φ.hom
  h_filtration_index : ∀ (i : ℕ) (hi : i < t₁.length),
    (iso (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (iso i hi.le).hom
  filtration_iso_2 : ∀ (i : ℕ) (hi : i < t₁.length),
    (t₂.center i).comap (iso i hi.le).hom = t₁.center i

def scheme_tower.filtration_iso.filtration_iso_to_over_refl {X : Scheme.{u}} {s₁ s₂ : scheme_tower X}
    (e : s₁.filtration_iso s₂) : scheme_tower.filtration_iso_over_equiv (Iso.refl X) s₁ s₂ where
  iso := e.iso
  length_eq := e.length_eq
  iso_zero_compat_3 := by
    rw [Iso.refl_hom, Category.comp_id]
    exact e.iso_zero_compat_3
  h_filtration_index := e.h_filtration_index
  filtration_iso_2 := e.filtration_iso_2

private theorem normalize_empty_list_is_nil {X : Scheme.{u}} :
    torsion_data.filter_non_top ([] : List X.IdealSheafData) = [] := rfl

private theorem normalize_cons_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    torsion_data.filter_non_top ((⊤ : X.IdealSheafData) :: L)
      = torsion_data.filter_non_top L := by
  simp [torsion_data.filter_non_top]

private theorem normalize_cons_ne_top_ideal_sheaf_smooth_resolution {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤)
    (L : List X.IdealSheafData) :
    torsion_data.filter_non_top (D :: L) = D :: torsion_data.filter_non_top L := by
  simp [torsion_data.filter_non_top, h]

private theorem normalize_singleton_ne_top {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤) :
    torsion_data.filter_non_top [D] = [D] := by
  rw [normalize_cons_ne_top_ideal_sheaf_smooth_resolution h, normalize_empty_list_is_nil]

theorem torsion_data.prefix_relation_implies_equal_entry {X : Scheme.{u}}
    (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (h₁ : E₁[j₁]'hj₁ ≠ ⊤) (h₂ : E₂[j₂]'hj₂ ≠ ⊤)
    (h : torsion_data.equivalent_non_top (E₁.take (j₁ + 1)) (E₂.take (j₂ + 1))) :
    torsion_data.equivalent_non_top (E₁.take j₁) (E₂.take j₂) ∧ E₁[j₁]'hj₁ = E₂[j₂]'hj₂ := by
  rw [torsion_data.equivalent_non_top_iff] at h
  have ht₁ : E₁.take (j₁ + 1) = E₁.take j₁ ++ [E₁[j₁]'hj₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₁]
    simp
  have ht₂ : E₂.take (j₂ + 1) = E₂.take j₂ ++ [E₂[j₂]'hj₂] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₂]
    simp
  rw [ht₁, ht₂, torsion_data.filter_non_top_append, torsion_data.filter_non_top_append,
    normalize_singleton_ne_top h₁, normalize_singleton_ne_top h₂] at h
  obtain ⟨hA, hB⟩ := List.append_inj' h rfl
  refine ⟨?_, ?_⟩
  · rw [torsion_data.equivalent_non_top_iff]
    exact hA
  · simpa using hB

theorem torsion_data.take_prefix_not_satisfies_predicate {X : Scheme.{u}}
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length) (h : E[j]'hj ≠ ⊤) :
    ¬ torsion_data.equivalent_non_top ([] : List X.IdealSheafData) (E.take (j + 1)) := by
  intro q_exists
  rw [torsion_data.equivalent_non_top_iff] at q_exists
  have ht : E.take (j + 1) = E.take j ++ [E[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [ht, torsion_data.filter_non_top_append, normalize_singleton_ne_top h,
    normalize_empty_list_is_nil] at q_exists
  have hlen := congrArg List.length q_exists
  simp [List.length_append] at hlen

end ideal_sheaf_smooth_resolution

end

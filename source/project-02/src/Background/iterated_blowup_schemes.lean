import Mathlib
import Background.ideal_sheaf_lifting
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

open Classical in
noncomputable def twisted_gl_map {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ) : Y.IdealSheafData :=
  if h : ∃ B : Y.IdealSheafData, F ^ m * B = A then h.choose else ⊤

theorem ideal_quotient_by_power_spec {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ)
    (h : ∃ B : Y.IdealSheafData, F ^ m * B = A) : F ^ m * twisted_gl_map A F m = A := by
  have hx : twisted_gl_map A F m = h.choose := dif_pos h
  rw [hx]
  exact h.choose_spec

private theorem map_comap_identity_is_self {X : Scheme.{u}} (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

@[simp]
theorem comap_identity_is_identity {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ideal_sheaf_data_comap (𝟙 X) Z = Z := by
  rw [ideal_sheaf_data_comap_eq, Scheme.IdealSheafData.comap_id]

private def iterated_blowup_schemes {X : Scheme.{u}} (Z : X.IdealSheafData) : ℕ → Scheme.{u}
  | 0 => X
  | (_ + 1) => ideal_sheaf_blowup Z

private def iterated_blowup_morphisms {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, iterated_blowup_schemes Z (i + 1) ⟶ iterated_blowup_schemes Z i
  | 0 => ideal_sheaf_blowup.proj Z
  | (_ + 1) => 𝟙 (ideal_sheaf_blowup Z)

private def tower_center_ideal_sheaf_smooth_resolution {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, (iterated_blowup_schemes Z i).IdealSheafData
  | 0 => Z
  | (_ + 1) => ⊤

private def tower_proj {X : Scheme.{u}} (Z : X.IdealSheafData) : ∀ i : ℕ, iterated_blowup_schemes Z i ⟶ X
  | 0 => 𝟙 X
  | (_ + 1) => ideal_sheaf_blowup.proj Z

private def tower_ideal {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (iterated_blowup_schemes Z i).IdealSheafData
  | 0 => I.comap (𝟙 X)
  | (_ + 1) => twisted_gl_map (I.comap (ideal_sheaf_blowup.proj Z)) (Z.comap (ideal_sheaf_blowup.proj Z)) m

private def tower_boundary {X : Scheme.{u}} (Z : X.IdealSheafData) (E : List X.IdealSheafData) :
    ∀ i : ℕ, List (iterated_blowup_schemes Z i).IdealSheafData
  | 0 => E.map (fun D => D.comap (𝟙 X))
  | (_ + 1) =>
      E.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z) Z) ++ [ideal_sheaf_data_comap (ideal_sheaf_blowup.proj Z) Z]

private theorem tower_center_valid {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) (hi : i < 1) :
    normalized_blowup (iterated_blowup_morphisms Z i) (tower_center_ideal_sheaf_smooth_resolution Z i) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show normalized_blowup (ideal_sheaf_blowup.proj Z) Z
  exact ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property Z

private def tower_length_one {X : Scheme.{u}} (Z : X.IdealSheafData) : scheme_tower X where
  length := 1
  obj := iterated_blowup_schemes Z
  map := iterated_blowup_morphisms Z
  isoZero := Iso.refl X
  center := tower_center_ideal_sheaf_smooth_resolution Z
  blowup_map := fun i hi => tower_center_valid Z i hi

private theorem tower_proj_succ {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) :
    tower_proj Z (i + 1) = iterated_blowup_morphisms Z i ≫ tower_proj Z i := by
  cases i with
  | zero =>
      show ideal_sheaf_blowup.proj Z = ideal_sheaf_blowup.proj Z ≫ 𝟙 X
      exact (Category.comp_id _).symm
  | succ j =>
      show ideal_sheaf_blowup.proj Z = 𝟙 (ideal_sheaf_blowup Z) ≫ ideal_sheaf_blowup.proj Z
      exact (Category.id_comp _).symm

private theorem tower_support_inclusion {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (add_order_eq_n : (Z.support : Set ↥X) ⊆ ideal_sheaf_vanishing_set I m) :
    ∀ i : ℕ, i < 1 →
      ((tower_center_ideal_sheaf_smooth_resolution Z i).support : Set ↥(iterated_blowup_schemes Z i)) ⊆ ideal_sheaf_vanishing_set (tower_ideal I Z m i) m := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show (Z.support : Set ↥X) ⊆ ideal_sheaf_vanishing_set (I.comap (𝟙 X)) m
  rw [Scheme.IdealSheafData.comap_id]
  exact add_order_eq_n

private theorem tower_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    ∀ i : ℕ, i < 1 →
      AlgebraicGeometry.Smooth ((tower_center_ideal_sheaf_smooth_resolution Z i).subschemeι ≫ tower_proj Z i ≫ p) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AlgebraicGeometry.Smooth (Z.subschemeι ≫ 𝟙 X ≫ p)
  rw [Category.id_comp]
  exact aeval_homogeneous_scaling_span_integrality_transcendence

private theorem tower_boundary_condition {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_regular_embedding_2 : locally_generated_by_chart p Z E) :
    ∀ i : ℕ, i < 1 →
      locally_generated_by_chart (tower_proj Z i ≫ p) (tower_center_ideal_sheaf_smooth_resolution Z i) (tower_boundary Z E i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show locally_generated_by_chart (𝟙 X ≫ p) Z (E.map (fun D => D.comap (𝟙 X)))
  rw [map_comap_identity_is_self E, Category.id_comp]
  exact h_regular_embedding_2

private theorem tower_ideal_power {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (gauss_valuation_on_polynomials : ∃ B : (ideal_sheaf_blowup Z).IdealSheafData,
      (Z.comap (ideal_sheaf_blowup.proj Z)) ^ m * B = I.comap (ideal_sheaf_blowup.proj Z)) :
    ∀ i : ℕ, i < 1 →
      ideal_sheaf_data_comap (iterated_blowup_morphisms Z i) (tower_center_ideal_sheaf_smooth_resolution Z i) ^ m * tower_ideal I Z m (i + 1) =
        (tower_ideal I Z m i).comap (iterated_blowup_morphisms Z i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show ideal_sheaf_data_comap (ideal_sheaf_blowup.proj Z) Z ^ m *
      twisted_gl_map (I.comap (ideal_sheaf_blowup.proj Z)) (Z.comap (ideal_sheaf_blowup.proj Z)) m =
    (I.comap (𝟙 X)).comap (ideal_sheaf_blowup.proj Z)
  rw [ideal_sheaf_data_comap_eq, Scheme.IdealSheafData.comap_id]
  exact ideal_quotient_by_power_spec _ _ _ gauss_valuation_on_polynomials

private theorem tower_boundary_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    ∀ i : ℕ, i < 1 →
      tower_boundary Z E (i + 1) =
        (tower_boundary Z E i).map (ideal_sheaf_data_ker_of_morphism (iterated_blowup_morphisms Z i) (tower_center_ideal_sheaf_smooth_resolution Z i)) ++
          [ideal_sheaf_data_comap (iterated_blowup_morphisms Z i) (tower_center_ideal_sheaf_smooth_resolution Z i)] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show E.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z) Z) ++ [ideal_sheaf_data_comap (ideal_sheaf_blowup.proj Z) Z] =
      (E.map (fun D => D.comap (𝟙 X))).map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z) Z) ++
        [ideal_sheaf_data_comap (ideal_sheaf_blowup.proj Z) Z]
  rw [map_comap_identity_is_self E]

namespace deformation_data_ideal_sheaf_smooth_resolution

def make_tower_data {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (Z : X.IdealSheafData)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (h_regular_embedding_2 : locally_generated_by_chart p Z E)
    (add_order_eq_n : (Z.support : Set ↥X) ⊆ ideal_sheaf_vanishing_set I m)
    (gauss_valuation_on_polynomials : ∃ B : (ideal_sheaf_blowup Z).IdealSheafData,
      (Z.comap (ideal_sheaf_blowup.proj Z)) ^ m * B = I.comap (ideal_sheaf_blowup.proj Z)) :
    deformation_data_ideal_sheaf_smooth_resolution p I m E where
  toscheme_tower := tower_length_one Z
  proj := tower_proj Z
  proj_zero := rfl
  proj_succ := fun i => tower_proj_succ Z i
  ideal := tower_ideal I Z m
  boundary := tower_boundary Z E
  derivation_closed_ideal_is_zero := rfl
  boundary_zero := rfl
  h_tower_cond := tower_support_inclusion I Z m add_order_eq_n
  boundary_chart_smooth_morphism := tower_smooth Z aeval_homogeneous_scaling_span_integrality_transcendence
  boundary_chart_satisfies_condition := tower_boundary_condition Z E h_regular_embedding_2
  tower_index_bound := tower_ideal_power I Z m gauss_valuation_on_polynomials
  h_tower := tower_boundary_succ Z E

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (h_regular_embedding_2 : locally_generated_by_chart p Z E)
  (add_order_eq_n : (Z.support : Set ↥X) ⊆ ideal_sheaf_vanishing_set I m)
  (gauss_valuation_on_polynomials : ∃ B : (ideal_sheaf_blowup Z).IdealSheafData,
    (Z.comap (ideal_sheaf_blowup.proj Z)) ^ m * B = I.comap (ideal_sheaf_blowup.proj Z))

@[simp]
theorem tower_data_length :
    (make_tower_data p I m E Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 add_order_eq_n gauss_valuation_on_polynomials).toscheme_tower.length = 1 := rfl

@[simp]
theorem tower_data_obj_succ (i : ℕ) :
    (make_tower_data p I m E Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 add_order_eq_n gauss_valuation_on_polynomials).toscheme_tower.obj (i + 1) = ideal_sheaf_blowup Z := rfl

theorem tower_data_obj_zero :
    (make_tower_data p I m E Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 add_order_eq_n gauss_valuation_on_polynomials).toscheme_tower.obj 0 = X := rfl

theorem tower_map_zero_eq_proj :
    (make_tower_data p I m E Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 add_order_eq_n gauss_valuation_on_polynomials).toscheme_tower.map 0 = ideal_sheaf_blowup.proj Z := rfl

theorem tower_proj_one_eq_proj :
    (make_tower_data p I m E Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 add_order_eq_n gauss_valuation_on_polynomials).proj 1 = ideal_sheaf_blowup.proj Z := rfl

theorem tower_center_zero_eq_Z :
    (make_tower_data p I m E Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 add_order_eq_n gauss_valuation_on_polynomials).toscheme_tower.center 0 = Z := rfl

theorem ideal_one_eq_comap_ideal :
    (make_tower_data p I m E Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 add_order_eq_n gauss_valuation_on_polynomials).ideal 1 =
      twisted_gl_map (I.comap (ideal_sheaf_blowup.proj Z)) (Z.comap (ideal_sheaf_blowup.proj Z)) m := rfl

theorem boundary_one_eq_map_append :
    (make_tower_data p I m E Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 add_order_eq_n gauss_valuation_on_polynomials).boundary 1 =
      E.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z) Z) ++ [ideal_sheaf_data_comap (ideal_sheaf_blowup.proj Z) Z] := rfl

end deformation_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

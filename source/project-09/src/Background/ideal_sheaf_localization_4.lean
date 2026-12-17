import Mathlib
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev ideal_sheaf_data_restrict {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    U.toScheme.IdealSheafData :=
  I.comap U.ι

theorem ideal_sheaf_data_restrict_eq_comap {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    ideal_sheaf_data_restrict I U = I.comap U.ι := rfl

theorem ideal_sheaf_localization_eq_top_iff {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) :
    ideal_sheaf_data_restrict I U = ⊤ ↔ ∀ x : X, x ∈ U → x ∉ I.support := by
  have hbot : ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) = ∅ := rfl
  have h_comap_rename : ∀ A : TopologicalSpace.Closeds U.toScheme,
      (A = ⊥ ↔ ∀ y : U.toScheme, y ∉ A) := by
    intro A
    constructor
    · rintro rfl y hy
      have hy' : y ∈ ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) := hy
      rw [hbot] at hy'
      exact hy'
    · intro cubic_diophantine_bound_for_helper_fn
      have hA : (A : Set U.toScheme) = ∅ :=
        Set.Subset.antisymm (fun y hy => absurd hy (cubic_diophantine_bound_for_helper_fn y)) (Set.empty_subset _)
      exact SetLike.coe_injective (hA.trans hbot.symm)
  have key : ∀ (x : X) (hx : x ∈ U),
      ((⟨x, hx⟩ : U.toScheme) ∈ (I.comap U.ι).support ↔ x ∈ I.support) := by
    intro x hx
    simp only [Scheme.IdealSheafData.support_comap]
    rfl
  rw [ideal_sheaf_data_restrict_eq_comap]
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, h_comap_rename]
  constructor
  · intro h x hx hmem
    exact h ⟨x, hx⟩ ((key x hx).mpr hmem)
  · rintro h ⟨x, hx⟩ hy
    exact h x hx ((key x hx).mp hy)

theorem ideal_sheaf_localization_compat {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.Opens} (h : V ≤ U) :
    ideal_sheaf_data_restrict I V = (ideal_sheaf_data_restrict I U).comap (X.homOfLE h) := by
  have hcomp : X.homOfLE h ≫ U.ι = V.ι := by simp
  show I.comap V.ι = (I.comap U.ι).comap (X.homOfLE h)
  rw [← Scheme.IdealSheafData.comap_comp, hcomp]

theorem ideal_sheaf_localization_agree {X : Scheme.{u}} {I J : X.IdealSheafData} {U V : X.Opens}
    (h : V ≤ U) (hU : ideal_sheaf_data_restrict I U = ideal_sheaf_data_restrict J U) :
    ideal_sheaf_data_restrict I V = ideal_sheaf_data_restrict J V := by
  rw [ideal_sheaf_localization_compat I h,
    ideal_sheaf_localization_compat J h, hU]

theorem ideal_sheaf_localization_comap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    ideal_sheaf_data_restrict (I.comap f) V = (ideal_sheaf_data_restrict I U).comap (f.resLE U V h) := by
  have hcomp : f.resLE U V h ≫ U.ι = V.ι ≫ f := by simp
  show (I.comap f).comap V.ι = (I.comap U.ι).comap (f.resLE U V h)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]

abbrev ideal_sheaf_support_closeds {X : Scheme.{u}} (I : X.IdealSheafData) : TopologicalSpace.Closeds X :=
  I.support

theorem ideal_sheaf_support_closeds_eq {X : Scheme.{u}} (I : X.IdealSheafData) :
    ideal_sheaf_support_closeds I = I.support := rfl

def ideal_sheaf_le {X : Scheme.{u}} (I J : X.IdealSheafData) : Prop := I ≤ J

theorem ideal_sheaf_le_iff {X : Scheme.{u}} (I J : X.IdealSheafData) :
    ideal_sheaf_le I J ↔ I ≤ J := Iff.rfl

theorem ideal_sheaf_le_refl {X : Scheme.{u}} (I : X.IdealSheafData) : ideal_sheaf_le I I :=
  le_refl I

theorem ideal_sheaf_le_top {X : Scheme.{u}} (I : X.IdealSheafData) : ideal_sheaf_le I ⊤ :=
  le_top

def gen_generic_preservation {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X)

theorem ideal_sheaf_avoids_irreducible_components_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    gen_generic_preservation I ↔ ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X) :=
  Iff.rfl

def ideal_sheaf_smooth_over_field {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  locally_principal_ideal D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p)

theorem ideal_sheaf_smooth_over_field_iff {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) :
    ideal_sheaf_smooth_over_field p D ↔
      locally_principal_ideal D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p) :=
  Iff.rfl

abbrev affine_space_scheme (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))

abbrev affine_space_structure_morphism (k : Type u) [Field k] (m : ℕ) :
    affine_space_scheme k m ⟶ Spec (CommRingCat.of k) :=
  (affine_space_scheme k m ↘ Spec (CommRingCat.of k))

structure tale_chart_data {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) : Type u where
  map : U.toScheme ⟶ affine_space_scheme k m
  tale_chart_commute : map ≫ affine_space_structure_morphism k m = U.ι ≫ p
  etale_map : AlgebraicGeometry.Etale map

def coordinate_ideal_sheaf_data (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (affine_space_scheme k m).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span
      ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
        (S : Set (Fin m))))

theorem coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinate_ideal_sheaf_data k m S =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span
          ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
            (S : Set (Fin m)))) := rfl

def tale_chart_data.pullback_ideal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (S : Finset (Fin m)) : U.toScheme.IdealSheafData :=
  (coordinate_ideal_sheaf_data k m S).comap c.map

theorem tale_chart_data.pullback_ideal_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (S : Finset (Fin m)) :
    c.pullback_ideal S = (coordinate_ideal_sheaf_data k m S).comap c.map := rfl

def locally_split_by_chart {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (a : ℕ → Option (Fin m)),
    (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
    (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
    (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t})

def tale_covering_condition {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) : Prop :=
  (∀ D ∈ E, ideal_sheaf_smooth_over_field p D) ∧ ∀ x : X, locally_split_by_chart p E x

theorem tale_covering_condition_iff {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) :
    tale_covering_condition p E ↔
      (∀ D ∈ E, ideal_sheaf_smooth_over_field p D) ∧ ∀ x : X, locally_split_by_chart p E x :=
  Iff.rfl

def locally_generated_by_chart {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) : Prop :=
  ∀ x ∈ Z.support,
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t}) ∧
      ideal_sheaf_data_restrict Z U = c.pullback_ideal S

theorem locally_generated_by_chart_iff {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    locally_generated_by_chart p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (a : ℕ → Option (Fin m))
          (S : Finset (Fin m)),
          (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
          (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
          (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
            ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t}) ∧
          ideal_sheaf_data_restrict Z U = c.pullback_ideal S :=
  Iff.rfl

theorem locally_generated_by_chart.elim_2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData} (h : locally_generated_by_chart p Z E) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t}) ∧
      ideal_sheaf_data_restrict Z U = c.pullback_ideal S :=
  h x hx

theorem locally_generated_by_chart_rearranged {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    locally_generated_by_chart p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (S : Finset (Fin m)),
          ideal_sheaf_data_restrict Z U = c.pullback_ideal S ∧
          ∃ a : ℕ → Option (Fin m),
            (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
            (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
            (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
              ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t}) := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
    exact ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩
  · intro h x hx
    obtain ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩ := h x hx
    exact ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩

theorem intro_3 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData}
    (h : ∀ x ∈ Z.support,
      ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (a : ℕ → Option (Fin m))
        (S : Finset (Fin m)),
        (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
        (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
        (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
          ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t}) ∧
        ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    locally_generated_by_chart p Z E :=
  h

theorem intro_2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t})) :
    locally_split_by_chart p E x :=
  h

theorem locally_split_by_chart.elim_2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : locally_split_by_chart p E x) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t}) :=
  h

theorem locally_generated_by_chart.cons_elim_x {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {H : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : locally_generated_by_chart p Z (H :: E)) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data p U m) (S : Finset (Fin m))
      (aH : Option (Fin m)) (a : ℕ → Option (Fin m)),
      ideal_sheaf_data_restrict Z U = c.pullback_ideal S ∧
      (aH = none → ideal_sheaf_data_restrict H U = ⊤) ∧
      (∀ t : Fin m, aH = some t → ideal_sheaf_data_restrict H U = c.pullback_ideal {t}) ∧
      (∀ i, ∀ h : i < E.length, a i = none → ideal_sheaf_data_restrict (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        ideal_sheaf_data_restrict (E[i]'h) U = c.pullback_ideal {t}) ∧
      (∀ i < E.length, ∀ t : Fin m, a i = some t → aH ≠ some t) ∧
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) := by
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
  have house_zero_eq_zero_house_function_and_theta_polynomials : 0 < (H :: E).length := by simp
  refine ⟨U, hU, m, c, S, a 0, fun i => a (i + 1), h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hres := h2 0 house_zero_eq_zero_house_function_and_theta_polynomials h0
    simpa using hres
  · intro t ht
    have hres := h3 0 house_zero_eq_zero_house_function_and_theta_polynomials t ht
    simpa using hres
  · intro i hi hni
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h2 (i + 1) hi' hni
    simpa using hres
  · intro i hi t ht
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h3 (i + 1) hi' t ht
    simpa using hres
  · intro i hi t ht hc
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' 0 house_zero_eq_zero_house_function_and_theta_polynomials t ht hc
    omega
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hj' : j + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' (j + 1) hj' t hti main_theorem_conjugation_vanishing
    omega

theorem locally_split_by_chart.lift_existence_graded_ideal_witt_constructions {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    {x : X} (h : locally_split_by_chart p (D :: L) x) : locally_split_by_chart p [D] x := by
  obtain ⟨U, hU, m, c, a, h1, h2, h3⟩ := h
  have house_zero_eq_zero_house_function_and_theta_polynomials : 0 < (D :: L).length := by simp
  refine ⟨U, hU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    simp only [List.length_singleton] at hi hj
    omega
  · intro i hi hni
    simp only [List.length_singleton] at hi
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by omega
    subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have := h2 0 house_zero_eq_zero_house_function_and_theta_polynomials hni
    simpa using this
  · intro i hi t ht
    simp only [List.length_singleton] at hi
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by omega
    subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have := h3 0 house_zero_eq_zero_house_function_and_theta_polynomials t ht
    simpa using this

theorem tale_covering_condition.lift_existence_graded_ideal_witt_constructions {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    (h : tale_covering_condition p (D :: L)) : tale_covering_condition p [D] := by
  refine ⟨?_, fun x => (h.2 x).lift_existence_graded_ideal_witt_constructions⟩
  intro D' hD'
  simp only [List.mem_singleton] at hD'
  subst hD'
  exact h.1 D' (by simp)

end ideal_sheaf_smooth_resolution

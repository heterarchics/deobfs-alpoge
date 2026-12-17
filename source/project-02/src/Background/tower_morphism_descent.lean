import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.saturation_ideal_localization
import Background.pullback_flat_equivalence
import Background.ideal_sheaf_pullback
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure morphism_of_tower_data {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : blowup_sequence X') (s : blowup_sequence X) where
  comp : ∀ i : ℕ, i ≤ t.length → (t.blowup_sequence_term i ⟶ s.blowup_sequence_term i)
  comp_zero : comp 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g
  pullback : ∀ i : ℕ, ∀ hi : i < t.length,
    IsPullback (comp (i + 1) hi) (t.blowup_sequence_step i) (s.blowup_sequence_step i) (comp i hi.le)
  length_eq : t.length = s.length
  center_eq : ∀ i : ℕ, ∀ hi : i < t.length,
    t.center i = (s.center i).comap (comp i hi.le)

namespace morphism_of_tower_data

variable {X' X : Scheme.{u}} {g : X' ⟶ X} {t : blowup_sequence X'} {s : blowup_sequence X}

theorem tower_morphism_implies (D : morphism_of_tower_data g t s) : morphism_respects_complexes g t s :=
  ⟨D.length_eq, D.comp, D.comp_zero, D.pullback, D.center_eq⟩

theorem tower_morphism_comp_zero_formula (D : morphism_of_tower_data g t s) :
    D.comp 0 (Nat.zero_le _) = t.isoZero.hom ≫ g ≫ s.isoZero.inv := by
  rw [← Category.assoc, ← D.comp_zero, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem flat_of_pullback_flat_base {W₁ W₂ W₃ w3 : Scheme.{u}}
    {fst : W₁ ⟶ W₂} {snd : W₁ ⟶ W₃} {f : W₂ ⟶ w3} {gg : W₃ ⟶ w3}
    (sq : IsPullback fst snd f gg) (hf : AlgebraicGeometry.Flat f) :
    AlgebraicGeometry.Flat snd :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq hf

theorem tower_morphism_components_flat [AlgebraicGeometry.Flat g] (D : morphism_of_tower_data g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have sq : IsPullback t.isoZero.hom (D.comp 0 hi) g s.isoZero.hom :=
        IsPullback.of_horiz_isIso ⟨D.comp_zero.symm⟩
      exact flat_of_pullback_flat_base sq inferInstance
  | succ j ih =>
      intro hi
      have hjl : j < t.length := hi
      exact flat_of_pullback_flat_base (D.pullback j hjl).flip (ih hjl.le)

theorem comp_surjective_2 [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    (D : morphism_of_tower_data g t s) (i : ℕ) (hi : i ≤ t.length) :
    AlgebraicGeometry.Surjective (D.comp i hi) :=
  (flat_surjective_of_truncated_complex_morphism g t s t.length D.comp D.comp_zero D.pullback i hi).2

end morphism_of_tower_data

noncomputable def morphism_respects_complexes.of_exists_comp {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : blowup_sequence X'} {s : blowup_sequence X} (h : morphism_respects_complexes g t s) :
    morphism_of_tower_data g t s where
  comp := h.2.choose
  comp_zero := h.2.choose_spec.1
  pullback := h.2.choose_spec.2.1
  length_eq := h.respects_complex_length_eq
  center_eq := h.2.choose_spec.2.2

theorem deformation_data_ideal_sheaf_smooth_resolution.length_le_underlying {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : deformation_data_ideal_sheaf_smooth_resolution p I m E) {i : ℕ} (hi : i ≤ t.length) :
    i ≤ t.to_ideal_sheaf_data.toblowup_sequence.length := by
  rw [deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain, scheme_tower.to_sphereLike_length]
  exact hi

theorem deformation_data_ideal_sheaf_smooth_resolution.length_lt_underlying {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : deformation_data_ideal_sheaf_smooth_resolution p I m E) {i : ℕ} (hi : i < t.length) :
    i < t.to_ideal_sheaf_data.toblowup_sequence.length := by
  rw [deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain, scheme_tower.to_sphereLike_length]
  exact hi

section Data

variable {k : Type u} [Field k] {X' X : Scheme.{u}} {q : X' ⟶ Spec (CommRingCat.of k)}
  {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : scheme_tower X}

def deformation_data_ideal_sheaf_smooth_resolution.pullback_map_x
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ d.obj i :=
  D.comp i (t.length_le_underlying hi)

theorem deformation_data_ideal_sheaf_smooth_resolution.pullback_map_eq_comp
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i ≤ t.length) :
    t.pullback_map_x D i hi = D.comp i (t.length_le_underlying hi) := rfl

theorem deformation_data_ideal_sheaf_smooth_resolution.pullback_map_zero_compat
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike) :
    t.pullback_map_x D 0 (Nat.zero_le _) ≫ d.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

theorem deformation_data_ideal_sheaf_smooth_resolution.pullback_map_flat [AlgebraicGeometry.Flat g]
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (t.pullback_map_x D i hi) := by
  rw [deformation_data_ideal_sheaf_smooth_resolution.pullback_map_eq_comp]
  exact D.tower_morphism_components_flat i (t.length_le_underlying hi)

theorem deformation_data_ideal_sheaf_smooth_resolution.pullback_map_surjective [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Surjective (t.pullback_map_x D i hi) := by
  rw [deformation_data_ideal_sheaf_smooth_resolution.pullback_map_eq_comp]
  exact D.comp_surjective_2 i (t.length_le_underlying hi)

theorem deformation_data_ideal_sheaf_smooth_resolution.length_eq_of_descent
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike) :
    t.length = d.length := by
  have h := D.length_eq
  rw [deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain] at h
  simpa only [scheme_tower.to_sphereLike_length] using h

theorem deformation_data_ideal_sheaf_smooth_resolution.pullback_square
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i < t.length) :
    IsPullback (t.pullback_map_x D (i + 1) (show i + 1 ≤ t.length from hi)) (t.map i) (d.map i)
      (t.pullback_map_x D i hi.le) := by
  have h := D.pullback i (t.length_lt_underlying hi)
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq, scheme_tower.to_sphereLike_map] at h
  exact h

theorem deformation_data_ideal_sheaf_smooth_resolution.pullback_map_commute
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i < t.length) :
    t.pullback_map_x D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.pullback_map_x D i hi.le :=
  (t.pullback_square D i hi).w

theorem deformation_data_ideal_sheaf_smooth_resolution.center_eq_comap
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i < t.length) :
    t.center i = (d.center i).comap (t.pullback_map_x D i hi.le) :=
  D.center_eq i (t.length_lt_underlying hi)

theorem deformation_data_ideal_sheaf_smooth_resolution.tower_map_center_comap_compatibility
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i < t.length) :
    ideal_sheaf_data_comap (t.map i) (t.center i) =
      (ideal_sheaf_data_comap (d.map i) (d.center i)).comap
        (t.pullback_map_x D (i + 1) (show i + 1 ≤ t.length from hi)) := by
  have hc : t.center i = (d.center i).comap (t.pullback_map_x D i hi.le) := t.center_eq_comap D i hi
  have hsq : t.pullback_map_x D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.pullback_map_x D i hi.le := t.pullback_map_commute D i hi
  rw [ideal_sheaf_data_comap_eq, ideal_sheaf_data_comap_eq, hc, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem deformation_data_ideal_sheaf_smooth_resolution.ideal_eq_comap
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (gauss_valuation_on_polynomials : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * B =
        (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (d.map i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (t.pullback_map_x D i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.pullback_map_x D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.pullback_map_zero_compat D
      rw [t.derivation_closed_ideal_is_zero, d.iterated_ideal_base_case I m, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, h0]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h_j_def : j < d.length := by
        have hlen := t.length_eq_of_descent D
        omega
      have hct : ideal_sheaf_data_comap (d.map j) (d.center j) ^ m * d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1) =
          (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (d.map j) :=
        d.iterated_ideal_divisibility I m j (gauss_valuation_on_polynomials j h_j_def)
      have h_extra_60 : ideal_sheaf_data_comap (t.map j) (t.center j) =
          (ideal_sheaf_data_comap (d.map j) (d.center j)).comap (t.pullback_map_x D (j + 1) hi) :=
        t.tower_map_center_comap_compatibility D j hj
      have hcomp : t.pullback_map_x D (j + 1) hi ≫ d.map j = t.map j ≫ t.pullback_map_x D j hj.le :=
        t.pullback_map_commute D j hj
      have ih_result_5 : t.ideal j = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (t.pullback_map_x D j hj.le) := ih hj.le
      have hsucc : ideal_sheaf_data_comap (t.map j) (t.center j) ^ m * t.ideal (j + 1) =
          (t.ideal j).comap (t.map j) := t.tower_index_bound j hj
      have main : ideal_sheaf_data_comap (t.map j) (t.center j) ^ m *
          (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1)).comap (t.pullback_map_x D (j + 1) hi) =
          ideal_sheaf_data_comap (t.map j) (t.center j) ^ m * t.ideal (j + 1) := by
        rw [hsucc, ih_result_5, h_extra_60, ← Scheme.IdealSheafData.comap_pow,
          ← Scheme.IdealSheafData.comap_mul, hct, ← Scheme.IdealSheafData.comap_comp,
          ← Scheme.IdealSheafData.comap_comp, hcomp]
      exact (((invertible_pullback
        (t.blowup_map j hj)).pow m).ideal_sheaf_mul_cancellation_eq main).symm

theorem deformation_data_ideal_sheaf_smooth_resolution.boundary_eq_map_comap [AlgebraicGeometry.Flat g]
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (h_det_nonzero : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.boundary i = (d.iterated_boundary_list E i).map (fun A => A.comap (t.pullback_map_x D i hi)) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.pullback_map_x D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.pullback_map_zero_compat D
      have key : ∀ A : X.IdealSheafData,
          (A.comap g).comap t.isoZero.hom =
            (A.comap d.isoZero.hom).comap (t.pullback_map_x D 0 hi) := by
        intro A
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h0]
      rw [deformation_data_ideal_sheaf_smooth_resolution.boundary_zero, scheme_tower.iterated_boundary_list_zero]
      simp only [List.map_map, Function.comp_def, key]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hlen : t.length = d.length := t.length_eq_of_descent D
      have h_j_def : j < d.length := by omega
      have : IsLocallyNoetherian (d.obj (j + 1)) := h_det_nonzero (j + 1) h_j_def
      have : IsLocallyNoetherian (t.obj (j + 1)) := aeval_cone_gen_resultant (j + 1) hi
      have : AlgebraicGeometry.Flat (t.pullback_map_x D j hj.le) := t.pullback_map_flat D j hj.le
      have hst : ∀ A : (d.obj j).IdealSheafData,
          ideal_sheaf_data_ker_of_morphism (t.map j) (t.center j) (A.comap (t.pullback_map_x D j hj.le)) =
            (ideal_sheaf_data_ker_of_morphism (d.map j) (d.center j) A).comap (t.pullback_map_x D (j + 1) hi) := by
        intro A
        have h := blowup_comap_flat_pullback_noetherian (d.map j)
          (t.pullback_map_x D j hj.le) (t.map j) (t.pullback_map_x D (j + 1) hi)
          (t.pullback_square D j hj) (d.center j) A (d.blowup_map j h_j_def)
        rw [h, t.center_eq_comap D j hj]
      have h_extra_60 : ideal_sheaf_data_comap (t.map j) (t.center j) =
          (ideal_sheaf_data_comap (d.map j) (d.center j)).comap (t.pullback_map_x D (j + 1) hi) :=
        t.tower_map_center_comap_compatibility D j hj
      rw [t.h_tower j hj, ih hj.le, d.iterated_boundary_list_succ E j]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, hst, h_extra_60]

end Data

end ideal_sheaf_smooth_resolution

end

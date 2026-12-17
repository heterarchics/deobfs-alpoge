import Mathlib
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem affine_patch_empty_is_bot (k : Type u) [Field k] (m : ℕ) :
    coordinate_ideal_sheaf_data k m (∅ : Finset (Fin m)) = ⊥ := by
  rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3]
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  ext U
  simp [Ideal.map_bot]

theorem affine_patch_singleton_is_coord (k : Type u) [Field k] (m : ℕ) (j : Fin m) :
    coordinate_ideal_sheaf_data k m {j} =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)}) := by
  have h : ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
      (({j} : Finset (Fin m)) : Set (Fin m))) =
      {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)} := by
    rw [Finset.coe_singleton, Set.image_singleton]
  rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, h]

def affine_patch_morphism (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    affine_space_scheme k m ⟶ affine_space_scheme k m :=
  AffineSpace.homOfVector (affine_space_structure_morphism k m)
    (fun i : ULift.{u} (Fin m) =>
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem tor_mult_is_iso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    affine_patch_morphism k m S s ≫ affine_space_structure_morphism k m = affine_space_structure_morphism k m := by
  apply AffineSpace.homOfVector_over

@[simp]
theorem tor_mult_coord_action (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (i : ULift.{u} (Fin m)) :
    (affine_patch_morphism k m S s).appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  exact AffineSpace.homOfVector_appTop_coord ..

theorem tor_mult_coord_in_S (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (affine_patch_morphism k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) *
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : (ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s := ⟨hj, hjs⟩
  rw [tor_mult_coord_action k m S s (ULift.up j : ULift.{u} (Fin m)), if_pos hc]

theorem tor_mult_coord_s_fixed (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) :
    (affine_patch_morphism k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : ¬ ((ULift.up s : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up s : ULift.{u} (Fin m)).down ≠ s) := by
    rintro ⟨-, h⟩
    exact h rfl
  rw [tor_mult_coord_action k m S s (ULift.up s : ULift.{u} (Fin m)), if_neg hc]

theorem tor_mult_coord_not_in_S (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (affine_patch_morphism k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) := by
  have hc : ¬ ((ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s) := fun h => hj h.1
  rw [tor_mult_coord_action k m S s (ULift.up j : ULift.{u} (Fin m)), if_neg hc]

theorem comap_singleton_in_S (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (coordinate_ideal_sheaf_data k m {j}).comap (affine_patch_morphism k m S s) =
      coordinate_ideal_sheaf_data k m {j} * coordinate_ideal_sheaf_data k m {s} := by
  rw [affine_patch_singleton_is_coord, affine_patch_singleton_is_coord,
    Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map,
    ← Scheme.IdealSheafData.ofIdealTop_mul, Ideal.map_span, Set.image_singleton,
    tor_mult_coord_in_S k m S s j hj hjs,
    Ideal.span_singleton_mul_span_singleton]

theorem comap_singleton_s_fixed (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    (coordinate_ideal_sheaf_data k m {s}).comap (affine_patch_morphism k m S s) = coordinate_ideal_sheaf_data k m {s} := by
  rw [affine_patch_singleton_is_coord, Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map,
    Ideal.map_span, Set.image_singleton, tor_mult_coord_s_fixed k m S s]

theorem comap_singleton_not_in_S (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (coordinate_ideal_sheaf_data k m {j}).comap (affine_patch_morphism k m S s) = coordinate_ideal_sheaf_data k m {j} := by
  rw [affine_patch_singleton_is_coord, Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map,
    Ideal.map_span, Set.image_singleton, tor_mult_coord_not_in_S k m S s j hj]

theorem comap_full_set_S (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    (coordinate_ideal_sheaf_data k m S).comap (affine_patch_morphism k m S s) = coordinate_ideal_sheaf_data k m {s} := by
  have key : Ideal.map ((affine_patch_morphism k m S s).appTop.hom)
      (Ideal.span
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m)))) =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      have hiS : i ∈ S := Finset.mem_coe.mp hi
      show (affine_patch_morphism k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ∈
          Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)}
      by_cases h : i = s
      · have h2 : (affine_patch_morphism k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
          rw [h]
          exact tor_mult_coord_s_fixed k m S s
        rw [h2]
        exact Ideal.mem_span_singleton_self _
      · rw [tor_mult_coord_in_S k m S s i hiS h]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : (affine_patch_morphism k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) ∈
          ((affine_patch_morphism k m S s).appTop.hom ''
            ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
              (S : Set (Fin m)))) :=
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hs))
      rw [tor_mult_coord_s_fixed k m S s] at hmem
      exact Ideal.subset_span hmem
  rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map, key,
    affine_patch_singleton_is_coord]

theorem comap_chart_functorial {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : tale_chart_data p U m) (c₁ : tale_chart_data p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_patch_morphism k m S s = g ≫ c.map) (T : Finset (Fin m)) :
    (c.pullback_ideal T).comap g =
      ((coordinate_ideal_sheaf_data k m T).comap (affine_patch_morphism k m S s)).comap c₁.map := by
  rw [tale_chart_data.pullback_ideal_eq, ← Scheme.IdealSheafData.comap_comp, ← hg,
    Scheme.IdealSheafData.comap_comp]

theorem comap_chart_singleton_in_S {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : tale_chart_data p U m) (c₁ : tale_chart_data p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_patch_morphism k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (c.pullback_ideal {j}).comap g = c₁.pullback_ideal {j} * c₁.pullback_ideal {s} := by
  rw [comap_chart_functorial c c₁ g hg {j},
    comap_singleton_in_S k m S s j hj hjs,
    Scheme.IdealSheafData.comap_mul]
  rfl

theorem comap_chart_singleton_s {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : tale_chart_data p U m) (c₁ : tale_chart_data p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_patch_morphism k m S s = g ≫ c.map) :
    (c.pullback_ideal {s}).comap g = c₁.pullback_ideal {s} := by
  rw [comap_chart_functorial c c₁ g hg {s},
    comap_singleton_s_fixed k m S s]
  rfl

theorem comap_chart_singleton_not_in_S {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : tale_chart_data p U m) (c₁ : tale_chart_data p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_patch_morphism k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∉ S) :
    (c.pullback_ideal {j}).comap g = c₁.pullback_ideal {j} := by
  rw [comap_chart_functorial c c₁ g hg {j},
    comap_singleton_not_in_S k m S s j hj]
  rfl

theorem comap_chart_full_set {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : tale_chart_data p U m) (c₁ : tale_chart_data p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_patch_morphism k m S s = g ≫ c.map) (hs : s ∈ S) :
    (c.pullback_ideal S).comap g = c₁.pullback_ideal {s} := by
  rw [comap_chart_functorial c c₁ g hg S,
    comap_full_set_S k m S s hs]
  rfl

end ideal_sheaf_smooth_resolution

end

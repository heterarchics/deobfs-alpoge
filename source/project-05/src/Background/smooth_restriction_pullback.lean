import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.smooth_factorization
import Background.ideal_sheaf_localization_4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace smooth_restriction_kernel_properties

variable {k : Type u} [Field k]

private theorem resLE_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Smooth f]
    (U : Y.Opens) : AlgebraicGeometry.Smooth (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (isPullback_morphismRestrict f U).flip ‹AlgebraicGeometry.Smooth f›

private theorem restriction_commutes_with_inclusion {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := by
  simp [Scheme.Hom.resLE_comp_ι]

private theorem kernel_comap_pullback_closed_immersion {X X' X'' X₂ : Scheme.{u}} {τ : X ⟶ X'} [IsClosedImmersion τ]
    {g : X'' ⟶ X'} {τ'' : X₂ ⟶ X''} {p : X₂ ⟶ X} (H : IsPullback p τ'' τ g) :
    τ''.ker = τ.ker.comap g := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion τ g, ← H.flip.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

private theorem kernel_restriction_closed_immersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (U : Y.Opens) :
    (f.resLE U (f ⁻¹ᵁ U) le_rfl).ker = f.ker.comap U.ι := by
  have H := (isPullback_morphismRestrict f U).flip
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact kernel_comap_pullback_closed_immersion H

private theorem kernel_compose_iso_closed_immersion {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (φ : Y ≅ Z) :
    (f ≫ φ.hom).ker = f.ker.comap φ.inv :=
  kernel_comap_pullback_closed_immersion (p := 𝟙 X) (IsPullback.of_horiz_isIso ⟨by simp⟩)

theorem property_pullback_smooth {X X' X'' X₂ : Scheme.{u}}
    {s : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} [IsClosedImmersion τ]
    {g : X'' ⟶ X'} [AlgebraicGeometry.Smooth g] {τ'' : X₂ ⟶ X''} {p : X₂ ⟶ X}
    {c : ℕ} (H : IsPullback p τ'' τ g) (h : smooth_restriction_kernel_properties s τ c) :
    smooth_restriction_kernel_properties (g ≫ s) τ'' c := by
  intro x
  obtain ⟨U, hU, q, hq, hqs, existence_of_differentiable_determinant_function⟩ := h (p.base x)
  have : AlgebraicGeometry.Smooth q := hq
  have : AlgebraicGeometry.Smooth (g.resLE U (g ⁻¹ᵁ U) le_rfl) := resLE_smooth g U
  have hw : τ.base (p.base x) = g.base (τ''.base x) :=
    congrArg (fun m : X₂ ⟶ X' => m.base x) H.w
  refine ⟨g ⁻¹ᵁ U, ?_, g.resLE U (g ⁻¹ᵁ U) le_rfl ≫ q, inferInstance, ?_, ?_⟩
  · show g.base (τ''.base x) ∈ U
    rw [← hw]
    exact hU
  · rw [Category.assoc, hqs, ← Category.assoc, restriction_commutes_with_inclusion g U, Category.assoc]
  · calc ideal_sheaf_data_restrict τ''.ker (g ⁻¹ᵁ U)
        = (τ.ker.comap g).comap (g ⁻¹ᵁ U).ι := by
          rw [ideal_sheaf_data_restrict_eq_comap, kernel_comap_pullback_closed_immersion H]
      _ = τ.ker.comap ((g ⁻¹ᵁ U).ι ≫ g) := by rw [Scheme.IdealSheafData.comap_comp]
      _ = τ.ker.comap (g.resLE U (g ⁻¹ᵁ U) le_rfl ≫ U.ι) := by rw [restriction_commutes_with_inclusion g U]
      _ = (τ.ker.comap U.ι).comap (g.resLE U (g ⁻¹ᵁ U) le_rfl) := by
          rw [Scheme.IdealSheafData.comap_comp]
      _ = ((coordinate_ideal_sheaf_data k c Finset.univ).comap q).comap
            (g.resLE U (g ⁻¹ᵁ U) le_rfl) := by rw [← ideal_sheaf_data_restrict_eq_comap, existence_of_differentiable_determinant_function]
      _ = (coordinate_ideal_sheaf_data k c Finset.univ).comap
            (g.resLE U (g ⁻¹ᵁ U) le_rfl ≫ q) := by rw [Scheme.IdealSheafData.comap_comp]

theorem property_restriction {X X' : Scheme.{u}}
    {s : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} [IsClosedImmersion τ] {c : ℕ}
    (h : smooth_restriction_kernel_properties s τ c) (O : X'.Opens) :
    smooth_restriction_kernel_properties (O.ι ≫ s) (τ.resLE O (τ ⁻¹ᵁ O) le_rfl) c := by
  intro x
  obtain ⟨U, hU, q, hq, hqs, existence_of_differentiable_determinant_function⟩ := h ((τ ⁻¹ᵁ O).ι.base x)
  have : AlgebraicGeometry.Smooth q := hq
  have : AlgebraicGeometry.Smooth O.ι := inferInstance
  have : AlgebraicGeometry.Smooth (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl) := resLE_smooth O.ι U
  have hw : O.ι.base ((τ.resLE O (τ ⁻¹ᵁ O) le_rfl).base x) = τ.base ((τ ⁻¹ᵁ O).ι.base x) :=
    congrArg (fun m : (τ ⁻¹ᵁ O).toScheme ⟶ X' => m.base x) (restriction_commutes_with_inclusion τ O)
  refine ⟨O.ι ⁻¹ᵁ U, ?_, O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl ≫ q, inferInstance, ?_, ?_⟩
  · show O.ι.base ((τ.resLE O (τ ⁻¹ᵁ O) le_rfl).base x) ∈ U
    rw [hw]
    exact hU
  · rw [Category.assoc, hqs, ← Category.assoc, restriction_commutes_with_inclusion O.ι U, Category.assoc]
  · calc ideal_sheaf_data_restrict (τ.resLE O (τ ⁻¹ᵁ O) le_rfl).ker (O.ι ⁻¹ᵁ U)
        = (τ.ker.comap O.ι).comap (O.ι ⁻¹ᵁ U).ι := by
          rw [ideal_sheaf_data_restrict_eq_comap, kernel_restriction_closed_immersion]
      _ = τ.ker.comap ((O.ι ⁻¹ᵁ U).ι ≫ O.ι) := by rw [Scheme.IdealSheafData.comap_comp]
      _ = τ.ker.comap (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl ≫ U.ι) := by rw [restriction_commutes_with_inclusion O.ι U]
      _ = (τ.ker.comap U.ι).comap (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl) := by
          rw [Scheme.IdealSheafData.comap_comp]
      _ = ((coordinate_ideal_sheaf_data k c Finset.univ).comap q).comap
            (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl) := by rw [← ideal_sheaf_data_restrict_eq_comap, existence_of_differentiable_determinant_function]
      _ = (coordinate_ideal_sheaf_data k c Finset.univ).comap
            (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl ≫ q) := by rw [Scheme.IdealSheafData.comap_comp]

theorem property_isomorphism_transport {X X' X'' : Scheme.{u}}
    {s : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} [IsClosedImmersion τ] {c : ℕ}
    (h : smooth_restriction_kernel_properties s τ c) (φ : X' ≅ X'')
    (s' : X'' ⟶ Spec (CommRingCat.of k)) (hφ : φ.hom ≫ s' = s) :
    smooth_restriction_kernel_properties s' (τ ≫ φ.hom) c := by
  intro x
  obtain ⟨U, hU, q, hq, hqs, existence_of_differentiable_determinant_function⟩ := h x
  have : AlgebraicGeometry.Smooth q := hq
  have : AlgebraicGeometry.Smooth φ.inv := inferInstance
  have : AlgebraicGeometry.Smooth (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl) := resLE_smooth φ.inv U
  have hs' : φ.inv ≫ s = s' := by rw [← hφ, Iso.inv_hom_id_assoc]
  refine ⟨φ.inv ⁻¹ᵁ U, ?_, φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl ≫ q, inferInstance, ?_, ?_⟩
  · show φ.inv.base ((τ ≫ φ.hom).base x) ∈ U
    have hb : φ.inv.base ((τ ≫ φ.hom).base x) = τ.base x :=
      congrArg (fun m : X ⟶ X' => m.base x) (by simp : (τ ≫ φ.hom) ≫ φ.inv = τ)
    rw [hb]
    exact hU
  · rw [Category.assoc, hqs, ← Category.assoc, restriction_commutes_with_inclusion φ.inv U, Category.assoc, hs']
  · calc ideal_sheaf_data_restrict (τ ≫ φ.hom).ker (φ.inv ⁻¹ᵁ U)
        = (τ.ker.comap φ.inv).comap (φ.inv ⁻¹ᵁ U).ι := by
          rw [ideal_sheaf_data_restrict_eq_comap, kernel_compose_iso_closed_immersion]
      _ = τ.ker.comap ((φ.inv ⁻¹ᵁ U).ι ≫ φ.inv) := by rw [Scheme.IdealSheafData.comap_comp]
      _ = τ.ker.comap (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl ≫ U.ι) := by
          rw [restriction_commutes_with_inclusion φ.inv U]
      _ = (τ.ker.comap U.ι).comap (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl) := by
          rw [Scheme.IdealSheafData.comap_comp]
      _ = ((coordinate_ideal_sheaf_data k c Finset.univ).comap q).comap
            (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl) := by rw [← ideal_sheaf_data_restrict_eq_comap, existence_of_differentiable_determinant_function]
      _ = (coordinate_ideal_sheaf_data k c Finset.univ).comap
            (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl ≫ q) := by rw [Scheme.IdealSheafData.comap_comp]

theorem property_source_isomorphism {X X' X₀ : Scheme.{u}}
    {s : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ}
    (h : smooth_restriction_kernel_properties s τ c) (e : X₀ ≅ X) :
    smooth_restriction_kernel_properties s (e.hom ≫ τ) c := by
  intro x
  obtain ⟨U, hU, q, hq, hqs, existence_of_differentiable_determinant_function⟩ := h (e.hom.base x)
  refine ⟨U, hU, q, hq, hqs, ?_⟩
  rw [ideal_sheaf_data_restrict_eq_comap, Scheme.Hom.ker_comp_of_isIso, ← ideal_sheaf_data_restrict_eq_comap, existence_of_differentiable_determinant_function]

end smooth_restriction_kernel_properties

end ideal_sheaf_smooth_resolution

end

import Mathlib
import Background.scheme_ideal_coprod
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_subscheme
import Background.ideal_sheaf_comap_support_3
import Background.smooth_subscheme_covering
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.smooth_ideal_local_support
import Background.ideal_sheaf_pullback
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_product_eval {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens) :
    ideal_sheaf_data_restrict (I * J) U = ideal_sheaf_data_restrict I U * ideal_sheaf_data_restrict J U :=
  Scheme.IdealSheafData.comap_mul I J U.ι

private theorem chart_map_commutes_with_projection {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U) :
    (π.resLE U V hV ≫ c.map) ≫ affine_space_structure_morphism k m = V.ι ≫ (π ≫ p) := by
  have h1 : π.resLE U V hV ≫ U.ι = V.ι ≫ π := by simp
  rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, h1, Category.assoc]

private theorem etale_chart_map_preserves_etale {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    AlgebraicGeometry.Etale (π.resLE U V hV ≫ c.map) := by
  have := he
  have := c.etale_map
  infer_instance

def tale_chart_data.in_list_map_comap {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) : tale_chart_data (π ≫ p) V m where
  map := π.resLE U V hV ≫ c.map
  tale_chart_commute := chart_map_commutes_with_projection p π c V hV
  etale_map := etale_chart_map_preserves_etale p π c V hV he

theorem tale_chart_data.chart_map_pullback_map_eq {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    (tale_chart_data.in_list_map_comap p π c V hV he).map = π.resLE U V hV ≫ c.map := rfl

theorem tale_chart_data.chart_map_pullback_finset_eq {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) (S : Finset (Fin m)) :
    (tale_chart_data.in_list_map_comap p π c V hV he).pullback_ideal S =
      (c.pullback_ideal S).comap (π.resLE U V hV) := by
  rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq, tale_chart_data.chart_map_pullback_map_eq,
    Scheme.IdealSheafData.comap_comp]

theorem smooth_disjoint_product_preserves_property {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (A B : X.IdealSheafData) (hA : ideal_sheaf_smooth_over_field p A) (hB : ideal_sheaf_smooth_over_field p B)
    (hAB : Disjoint (A.support : Set X) (B.support : Set X)) :
    ideal_sheaf_smooth_over_field p (A * B) := by
  refine ideal_sheaf_data_property_from_local_condition (p := p) (A * B) ?_
  intro x
  by_cases hxA : x ∈ A.support
  · have hxB : x ∉ B.support := fun h => Set.disjoint_left.mp hAB hxA h
    obtain ⟨U, m, c, j, hxU, hAU⟩ :=
      support_local_description p A hA x hxA
    refine ⟨U ⊓ B.support.compl, ⟨hxU, hxB⟩, m, c.restrict_embedding_to_smaller_subalgebra inf_le_left, Or.inr ⟨j, ?_⟩⟩
    have h_volume_ne_top : ideal_sheaf_data_restrict B (U ⊓ B.support.compl) = ⊤ := by
      refine (ideal_sheaf_localization_eq_top_iff ..).mpr ?_
      intro y hy
      exact hy.2
    have hc := section_restriction_compat (U := U) (V := U ⊓ B.support.compl)
      inf_le_left c A {j} hAU
    rw [ideal_sheaf_product_eval, h_volume_ne_top, Scheme.IdealSheafData.mul_top, hc]
  · by_cases hxB : x ∈ B.support
    · obtain ⟨U, m, c, j, hxU, support_subset_4⟩ :=
        support_local_description p B hB x hxB
      refine ⟨U ⊓ A.support.compl, ⟨hxU, hxA⟩, m, c.restrict_embedding_to_smaller_subalgebra inf_le_left, Or.inr ⟨j, ?_⟩⟩
      have vol_ne_top : ideal_sheaf_data_restrict A (U ⊓ A.support.compl) = ⊤ := by
        refine (ideal_sheaf_localization_eq_top_iff ..).mpr ?_
        intro y hy
        exact hy.2
      have hc := section_restriction_compat (U := U) (V := U ⊓ A.support.compl)
        inf_le_left c B {j} support_subset_4
      rw [ideal_sheaf_product_eval, vol_ne_top, Scheme.IdealSheafData.top_mul, hc]
    · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
        smooth_point_has_local_etale_chart_in_given_open p x (A.support.compl ⊓ B.support.compl) ⟨hxA, hxB⟩
      refine ⟨U, hxU, m, c, Or.inl ?_⟩
      have h_sheaf_restriction_top : ideal_sheaf_data_restrict A (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (ideal_sheaf_localization_eq_top_iff ..).mpr ?_
        intro y hy
        exact hy.1
      have restrict_eq_top : ideal_sheaf_data_restrict B (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (ideal_sheaf_localization_eq_top_iff ..).mpr ?_
        intro y hy
        exact hy.2
      have vol_ne_top : ideal_sheaf_data_restrict A U = ⊤ := section_top_restriction_top A hUW h_sheaf_restriction_top
      have h_volume_ne_top : ideal_sheaf_data_restrict B U = ⊤ := section_top_restriction_top B hUW restrict_eq_top
      rw [ideal_sheaf_product_eval, vol_ne_top, h_volume_ne_top, Scheme.IdealSheafData.mul_top]

private theorem comap_ideal_sheaf_top_outside_support {X X' : Scheme.{u}} (π : X' ⟶ X)
    (B : X.IdealSheafData) (V : X'.Opens) (hV : ∀ y : X', y ∈ V → π.base y ∉ B.support) :
    ideal_sheaf_data_restrict (B.comap π) V = ⊤ := by
  have hcc : B.comap (V.ι ≫ π) = (B.comap π).comap V.ι := by
    rw [Scheme.IdealSheafData.comap_comp]
  have htop : B.comap (V.ι ≫ π) = ⊤ := by
    refine comap_top_of_disjoint_support (V.ι ≫ π) B ?_
    intro y
    have hy : V.ι.base y ∈ Set.range V.ι.base := Set.mem_range_self y
    rw [Scheme.Opens.range_ι] at hy
    have h2 : π.base (V.ι.base y) ∉ B.support := hV _ hy
    simpa using h2
  rw [ideal_sheaf_data_restrict_eq_comap, ← hcc]
  exact htop

theorem smooth_pullback_preserves_ideal_sheaf_condition {X X' : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X' ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (Z B : X.IdealSheafData)
    (hπ : normalized_blowup π Z) (hB : ideal_sheaf_smooth_over_field p B)
    (h_support_subset_7 : Disjoint (Z.support : Set X) (B.support : Set X)) :
    ideal_sheaf_smooth_over_field (π ≫ p) (B.comap π) := by
  refine ideal_sheaf_data_property_from_local_condition (B.comap π) ?_
  intro x'
  by_cases hx : π.base x' ∈ B.support
  · obtain ⟨U, m, c, j, hxU, support_subset_4⟩ :=
      support_local_description p B hB (π.base x') hx
    have h_is_integral_17 : π.base x' ∉ Z.support := fun morphism_evaluation_at_points => (Set.disjoint_left.mp h_support_subset_7 morphism_evaluation_at_points) hx
    have h_prod_bound_3 : (U ⊓ Z.support.compl : X.Opens) ≤ U := inf_le_left
    have h_not_in_support : ∀ y : X, y ∈ (U ⊓ Z.support.compl : X.Opens) → y ∉ Z.support :=
      fun y hy => hy.2
    have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl : X.Opens)) :=
      restriction_is_iso_off_support hπ (U ⊓ Z.support.compl : X.Opens) h_not_in_support
    have h_is_iso_5 : IsIso (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := by
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact hiso
    have he : AlgebraicGeometry.Etale (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := inferInstance
    have hxV : x' ∈ (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) := ⟨hxU, h_is_integral_17⟩
    refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens), hxV, m,
      tale_chart_data.in_list_map_comap p π (c.restrict_embedding_to_smaller_subalgebra h_prod_bound_3)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl he, Or.inr ⟨j, ?_⟩⟩
    rw [tale_chart_data.chart_map_pullback_finset_eq,
      ideal_sheaf_localization_comap π B (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl,
      section_restriction_compat h_prod_bound_3 c B {j} support_subset_4]
  · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
      smooth_point_has_local_etale_chart_in_given_open (π ≫ p) x' (π ⁻¹ᵁ B.support.compl) hx
    refine ⟨U, hxU, m, c, Or.inl ?_⟩
    refine comap_ideal_sheaf_top_outside_support π B U ?_
    intro y hy
    have hy' : y ∈ π ⁻¹ᵁ B.support.compl := hUW hy
    exact hy'

theorem pullback_mul_disjoint_support {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z A B : X.IdealSheafData)
    (h_omega_bound : Disjoint (B.support : Set X) (Z.support : Set X)) :
    ideal_sheaf_data_ker_of_morphism π Z (A * B) = ideal_sheaf_data_ker_of_morphism π Z A * B.comap π := by
  have h_quasi_compact_6 : QuasiCompact (complement_support_inclusion_morphism π Z (A * B)) :=
    ideal_sheaf_smooth_resolution.pullback_ideal_quasi_compact_locally_noetherian π Z (A * B)
  have h_coeff_bounded : QuasiCompact (complement_support_inclusion_morphism π Z A) :=
    ideal_sheaf_smooth_resolution.pullback_ideal_quasi_compact_locally_noetherian π Z A
  refine ideal_sheaf_data_eq_of_pointwise_cover _ _ ?_
  intro x
  by_cases hx : π.base x ∈ Z.support
  · have hxB : π.base x ∉ B.support := fun hB => (Set.disjoint_left.mp h_omega_bound hB) hx
    refine ⟨π ⁻¹ᵁ B.support.compl, ?_, ?_⟩
    · exact hxB
    · have hs_witness : ∀ y : X', y ∈ π ⁻¹ᵁ B.support.compl → π.base y ∉ B.support := by
        intro y hy
        exact hy
      have h_volume_ne_top : ideal_sheaf_data_restrict (B.comap π) (π ⁻¹ᵁ B.support.compl) = ⊤ :=
        comap_ideal_sheaf_top_outside_support π B _ hs_witness
      have h_comap_top : B.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) = ⊤ := by
        rw [Scheme.IdealSheafData.comap_comp]
        exact h_volume_ne_top
      have hD : (A * B).comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π)
          = A.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) := by
        rw [Scheme.IdealSheafData.comap_mul, h_comap_top, Scheme.IdealSheafData.mul_top]
      rw [ideal_sheaf_product_eval, h_volume_ne_top, Scheme.IdealSheafData.mul_top,
        pushforward_restrict_open π Z (A * B) (π ⁻¹ᵁ B.support.compl),
        pushforward_restrict_open π Z A (π ⁻¹ᵁ B.support.compl)]
      exact pushforward_ideal_sheaf_congr _ _ Z (A * B) Z A rfl hD
  · refine ⟨π ⁻¹ᵁ Z.support.compl, ?_, ?_⟩
    · exact hx
    · have hs_witness : ∀ y : X', y ∈ π ⁻¹ᵁ Z.support.compl → π.base y ∉ Z.support := by
        intro y hy
        exact hy
      rw [comap_eq_pointwise_off_support π Z (A * B) _ hs_witness,
        Scheme.IdealSheafData.comap_mul, ideal_sheaf_product_eval, ideal_sheaf_product_eval,
        comap_eq_pointwise_off_support π Z A _ hs_witness]

end ideal_sheaf_smooth_resolution

end

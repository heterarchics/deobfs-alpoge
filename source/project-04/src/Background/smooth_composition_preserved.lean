import Mathlib
import Background.blowup_complement_iso
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.smooth_subscheme_covering
import Background.ideal_sheaf_localization_4
import Background.affine_space_smoothness
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {Z : X.IdealSheafData}
  {E : List X.IdealSheafData}

theorem smooth_triple_preserved_under_composition (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) :
    locally_generated_by_chart (π ≫ p) (ideal_sheaf_data_comap π Z) [] := by
  rw [locally_generated_by_chart_iff]
  intro x hx
  rw [ideal_sheaf_data_comap_eq] at hx
  have hy : π.base x ∈ Z.support := by
    simp only [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := morphism_evaluation_at_points.elim_2 hy
  have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
  obtain ⟨s, hs, hxs⟩ := chosen_lifted_charts_cover π c S hπ hZU x hxU
  refine ⟨(choose_lifted_chart π c S hπ hZU s hs).domain, hxs, m,
    (choose_lifted_chart π c S hπ hZU s hs).invert_coordinate, fun _ => none, {s}, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact lifted_chart_data.comap_domain_singleton
      (choose_lifted_chart π c S hπ hZU s hs) Z hs hZU

theorem smooth_pair_preserved_under_composition (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) :
    ideal_sheaf_smooth_over_field (π ≫ p) (ideal_sheaf_data_comap π Z) := by
  have hsmooth : Smooth ((ideal_sheaf_data_comap π Z).subschemeι ≫ (π ≫ p)) :=
    smooth_subscheme_of (ideal_sheaf_data_comap π Z) []
      (smooth_triple_preserved_under_composition morphism_evaluation_at_points hπ)
  have h_locally_principal_4 : locally_principal_ideal (ideal_sheaf_data_comap π Z) := by
    rw [ideal_sheaf_data_comap_eq]
    exact hπ.1
  exact (ideal_sheaf_smooth_over_field_iff (π ≫ p) (ideal_sheaf_data_comap π Z)).mpr ⟨h_locally_principal_4, hsmooth⟩

private theorem smooth_of_local_chart_condition {Y : Scheme.{u}} {K : Type u}
    [Field K] {q : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (c : tale_chart_data q V n) :
    Smooth (V.ι ≫ q) := by
  have := c.etale_map
  have aeval_homogeneous_scaling_span_integrality_transcendence : Smooth c.map := inferInstance
  have hsa : Smooth (affine_space_structure_morphism K n) := affine_space_smoothness K n
  rw [← c.tale_chart_commute]
  infer_instance

theorem smooth_preserved_under_composition_with_condition [Smooth p] (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) :
    Smooth (π ≫ p) := by
  have key : ∀ x : ↥X₁, ∃ V : X₁.Opens, x ∈ V ∧ Smooth (V.ι ≫ (π ≫ p)) := by
    intro x
    by_cases hxs : π.base x ∈ Z.support
    · obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := morphism_evaluation_at_points.elim_2 hxs
      have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
      obtain ⟨s, hs, hxB⟩ := chosen_lifted_charts_cover π c S hπ hZU x hxU
      exact ⟨(choose_lifted_chart π c S hπ hZU s hs).domain, hxB,
        smooth_of_local_chart_condition (choose_lifted_chart π c S hπ hZU s hs).invert_coordinate⟩
    · refine ⟨π ⁻¹ᵁ Z.support.compl, hxs, ?_⟩
      have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
        normalized_blowup_is_isomorphism_on_complement X X₁ π Z hπ
      have h1 : (π ⁻¹ᵁ Z.support.compl).ι ≫ (π ≫ p) =
          AlgebraicGeometry.morphismRestrict π Z.support.compl ≫
            (Scheme.Opens.ι Z.support.compl ≫ p) := by
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      rw [h1]
      infer_instance
  choose U hU aeval_homogeneous_scaling_span_integrality_transcendence using key
  have h_cover_4 : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact smooth_local_on_cover (π ≫ p) U h_cover_4 aeval_homogeneous_scaling_span_integrality_transcendence

theorem smooth_pair_empty_list_composition
    (morphism_evaluation_at_points : locally_generated_by_chart p Z ([] : List X.IdealSheafData)) (hπ : normalized_blowup π Z) :
    ideal_sheaf_smooth_over_field (π ≫ p) (ideal_sheaf_data_comap π Z) :=
  smooth_pair_preserved_under_composition morphism_evaluation_at_points hπ

theorem smooth_preserved_empty_list_composition [Smooth p]
    (morphism_evaluation_at_points : locally_generated_by_chart p Z ([] : List X.IdealSheafData)) (hπ : normalized_blowup π Z) :
    Smooth (π ≫ p) :=
  smooth_preserved_under_composition_with_condition morphism_evaluation_at_points hπ

end ideal_sheaf_smooth_resolution

import Mathlib
import Background.variable_ideal_rees_algebra
import Background.smooth_subscheme_covering
import Background.ideal_data_subscheme
import Background.ideal_sheaf_localization_4
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.ideal_sheaf_sup_decomposition
import Background.boundary_components
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace boundary_chart_stratification

theorem boundary_stratification_union_closed (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ maximal_irreducible_components T.boundary J) :
    IsClosed (⋃₀ 𝒞) := by
  classical
  have hfin : 𝒞.Finite := Set.Finite.subset (boundary_components_finite T hT J) h𝒞
  rw [Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion
    (fun C hC => boundary_components_is_closed T.boundary J C (h𝒞 hC))

theorem boundary_stratification_subscheme_closed (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ maximal_irreducible_components T.boundary J)
    (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    IsClosed ((subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package : Set ↥(sup_ideal_from_list T.boundary J).subscheme)) := by
  have hK : IsClosed (⋃₀ 𝒞) := boundary_stratification_union_closed T hT J 𝒞 h𝒞
  have h1 : IsOpen ((⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)ᶜ) := by
    rw [← Set.preimage_compl]
    exact ((sup_ideal_from_list T.boundary J).subschemeι ⁻¹ᵁ ⟨(⋃₀ 𝒞)ᶜ, hK.isOpen_compl⟩).isOpen
  exact isOpen_compl_iff.mp h1

theorem boundary_chart_cover_eq_compose (T : torsion_data.{u})
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package
      = ideal_data_of_open_subscheme (sup_ideal_from_list T.boundary J) (subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package) := by
  rw [ideal_sheaf_data_from_cover_unfold, ideal_data_of_open_subscheme_unfold]

theorem boundary_chart_smooth_morphism : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ maximal_irreducible_components T.boundary J,
        ∀ (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).subschemeι ≫ T.stratum_inclusion) := by
  intro T hT J 𝒞 h𝒞 base_result_concludes_main_package
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((sup_ideal_from_list T.boundary J).subschemeι ≫ T.stratum_inclusion) :=
    ideal_sheaf_sup_decomposition.boundary_stratum_smooth T hT J
  rw [boundary_chart_cover_eq_compose T J 𝒞 base_result_concludes_main_package]
  exact smooth_preserved_by_ideal_data_open (sup_ideal_from_list T.boundary J)
    (subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package)
    (boundary_stratification_subscheme_closed T hT J 𝒞 h𝒞 base_result_concludes_main_package) T.stratum_inclusion

theorem boundary_chart_satisfies_condition : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ maximal_irreducible_components T.boundary J,
        ∀ (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          locally_generated_by_chart T.stratum_inclusion (ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package) T.boundary := by
  classical
  intro T hT J 𝒞 h𝒞 base_result_concludes_main_package
  refine intro_3 ?_
  intro x hx
  have is_closed_inst : IsClosed
      ((subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package : Set ↥(sup_ideal_from_list T.boundary J).subscheme)) :=
    boundary_stratification_subscheme_closed T hT J 𝒞 h𝒞 base_result_concludes_main_package
  have hce : ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package
      = ideal_data_of_open_subscheme (sup_ideal_from_list T.boundary J) (subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package) :=
    boundary_chart_cover_eq_compose T J 𝒞 base_result_concludes_main_package
  have h_base_in_image_2 : x ∈ ⇑(sup_ideal_from_list T.boundary J).subschemeι.base ''
      ((subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package : Set ↥(sup_ideal_from_list T.boundary J).subscheme)) := by
    rw [← support_of_ideal_data_open (sup_ideal_from_list T.boundary J)
      (subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package) is_closed_inst, ← hce]
    exact hx
  obtain ⟨U₁, h_gaussian_emb, hU₁⟩ := exists_open_containing_point_in_closed_image (sup_ideal_from_list T.boundary J)
    (subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package) x h_base_in_image_2
  obtain ⟨U₀, h_neighborhood_2, m, c₀, a, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication⟩ :=
    (((tale_covering_condition_iff T.stratum_inclusion T.boundary).mp hT.tale_covering_3).2 x).elim_2
  have hxV : x ∈ U₀ ⊓ U₁ := ⟨h_neighborhood_2, h_gaussian_emb⟩
  have in_ideal_support : x ∈ ((sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) := by
    have hxs : x ∈ ⋃₀ 𝒞 := by
      rw [← boundary_section_support_eq_union T hT J 𝒞 h𝒞 base_result_concludes_main_package]
      exact hx
    obtain ⟨C, hC, hxC⟩ := hxs
    exact (h𝒞 hC).2.1 hxC
  have hbs : ideal_sheaf_data_restrict (sup_ideal_from_list T.boundary J) (U₀ ⊓ U₁)
      = ⨆ j ∈ J, ideal_sheaf_data_restrict (T.boundary.get j) (U₀ ⊓ U₁) :=
    ideal_sheaf_sup_decomposition.evaluation_commutes_with_finset_sup (U₀ ⊓ U₁) (fun j => T.boundary.get j) J
  have h4 : ideal_sheaf_data_restrict (ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package) (U₀ ⊓ U₁)
      = ideal_sheaf_data_restrict (sup_ideal_from_list T.boundary J) (U₀ ⊓ U₁) := by
    rw [hce]
    exact ideal_data_open_preimage_eq (sup_ideal_from_list T.boundary J)
      (subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package) is_closed_inst (U₀ ⊓ U₁)
      (le_trans (Scheme.Hom.preimage_mono _ inf_le_right) hU₁)
  have index_surjective : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    by_cases hn : a (j : ℕ) = none
    · exfalso
      have htop : ideal_sheaf_data_restrict (T.boundary.get j) (U₀ ⊓ U₁) = ⊤ :=
        section_top_restriction_top (T.boundary.get j) inf_le_left
          (main_implication_one_holds_number_theoretic_transfer (j : ℕ) j.isLt hn)
      have hle : ideal_sheaf_data_restrict (T.boundary.get j) (U₀ ⊓ U₁)
          ≤ ⨆ i ∈ J, ideal_sheaf_data_restrict (T.boundary.get i) (U₀ ⊓ U₁) :=
        le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) =>
          ideal_sheaf_data_restrict (T.boundary.get i) (U₀ ⊓ U₁)) j hj
      rw [htop] at hle
      have h_in_ideal_prod : ideal_sheaf_data_restrict (sup_ideal_from_list T.boundary J) (U₀ ⊓ U₁) = ⊤ :=
        hbs.trans (top_le_iff.mp hle)
      exact Scheme.IdealSheafData.comap_top_not_mem_support (sup_ideal_from_list T.boundary J)
        h_in_ideal_prod hxV in_ideal_support
    · exact Option.ne_none_iff_exists'.mp hn
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t => ∃ j ∈ J, a (j : ℕ) = some t), by intro t; simp⟩
  have key : ∀ j ∈ J, ∃ t : Fin m, t ∈ S ∧
      ideal_sheaf_data_restrict (T.boundary.get j) (U₀ ⊓ U₁)
        = (c₀.restrict_embedding_to_smaller_subalgebra (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).pullback_ideal {t} := by
    intro j hj
    obtain ⟨t, hat⟩ := index_surjective j hj
    exact ⟨t, (hS t).mpr ⟨j, hj, hat⟩,
      section_restriction_compat inf_le_left c₀ (T.boundary.get j) {t}
        (analytic_equiv_property_implication (j : ℕ) j.isLt t hat)⟩
  have graded_eigenvector_fixed : ∀ t ∈ S, ∃ j ∈ J,
      (c₀.restrict_embedding_to_smaller_subalgebra (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).pullback_ideal {t}
        = ideal_sheaf_data_restrict (T.boundary.get j) (U₀ ⊓ U₁) := by
    intro t ht
    obtain ⟨j, hj, hat⟩ := (hS t).mp ht
    exact ⟨j, hj, (section_restriction_compat inf_le_left c₀ (T.boundary.get j) {t}
      (analytic_equiv_property_implication (j : ℕ) j.isLt t hat)).symm⟩
  refine ⟨U₀ ⊓ U₁, hxV, m, c₀.restrict_embedding_to_smaller_subalgebra (inf_le_left : U₀ ⊓ U₁ ≤ U₀), a, S, imaginary_part_inequality, ?_, ?_, ?_⟩
  · intro i hi opaque_X_property_from_group_data
    exact section_top_restriction_top _ inf_le_left (main_implication_one_holds_number_theoretic_transfer i hi opaque_X_property_from_group_data)
  · intro i hi t is_match_at
    exact section_restriction_compat inf_le_left c₀ _ {t} (analytic_equiv_property_implication i hi t is_match_at)
  · rw [h4, hbs, ideal_sheaf_sup_decomposition.finset_sup_decomposition_ideal_sheaf_sup_decomposition_3 T.stratum_inclusion (U₀ ⊓ U₁) m
      (c₀.restrict_embedding_to_smaller_subalgebra (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) S]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · intro j hj
      obtain ⟨t, htS, heq⟩ := key j hj
      rw [heq]
      exact le_iSup₂ (f := fun (t : Fin m) (_ : t ∈ S) =>
        (c₀.restrict_embedding_to_smaller_subalgebra (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).pullback_ideal {t}) t htS
    · intro t ht
      obtain ⟨j, hj, heq⟩ := graded_eigenvector_fixed t ht
      rw [heq]
      exact le_iSup₂ (f := fun (j : Fin T.boundary.length) (_ : j ∈ J) =>
        ideal_sheaf_data_restrict (T.boundary.get j) (U₀ ⊓ U₁)) j hj

end boundary_chart_stratification

end ideal_sheaf_smooth_resolution

end

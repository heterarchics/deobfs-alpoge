import Mathlib
import Background.toric_affine_patch_morphism
import Background.variable_ideal_rees_algebra
import Background.smooth_subscheme_covering
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_order_bound
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_sup_decomposition

theorem comap_commutes_with_finset_sup {X Y : Scheme.{u}} {ι : Type v} (f : X ⟶ Y)
    (I : ι → Y.IdealSheafData) (S : Finset ι) :
    (⨆ j ∈ S, I j).comap f = ⨆ j ∈ S, (I j).comap f := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.iSup_insert, Finset.iSup_insert, Scheme.IdealSheafData.comap_sup, ih]

theorem evaluation_commutes_with_finset_sup {X : Scheme.{u}} {ι : Type v} (U : X.Opens)
    (I : ι → X.IdealSheafData) (S : Finset ι) :
    ideal_sheaf_data_restrict (⨆ j ∈ S, I j) U = ⨆ j ∈ S, ideal_sheaf_data_restrict (I j) U :=
  comap_commutes_with_finset_sup U.ι I S

private theorem ofIdealTop_preserves_sup {X : Scheme.{u}} [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop, Ideal.map_sup]

theorem insert_decomposes (k : Type u) [Field k] (m : ℕ) (j : Fin m)
    (S : Finset (Fin m)) :
    coordinate_ideal_sheaf_data k m (insert j S) =
      coordinate_ideal_sheaf_data k m {j} ⊔ coordinate_ideal_sheaf_data k m S := by
  classical
  rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.coe_singleton,
    Set.image_singleton, ofIdealTop_preserves_sup]

theorem finset_sup_decomposition_ideal_sheaf_sup_decomposition_2 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinate_ideal_sheaf_data k m S = ⨆ j ∈ S, coordinate_ideal_sheaf_data k m {j} := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [affine_patch_empty_is_bot]
  · intro a s _ ih
    rw [insert_decomposes, ih, Finset.iSup_insert]

theorem finset_sup_decomposition_ideal_sheaf_sup_decomposition_3 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) (c : tale_chart_data p U m)
    (S : Finset (Fin m)) :
    c.pullback_ideal S = ⨆ j ∈ S, c.pullback_ideal {j} := by
  rw [tale_chart_data.pullback_ideal_eq, finset_sup_decomposition_ideal_sheaf_sup_decomposition_2, comap_commutes_with_finset_sup]
  exact iSup_congr fun j => iSup_congr fun _ => (c.pullback_ideal_eq {j}).symm

theorem boundary_divisor_value_one : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → ideal_sheaf_order D x = 1 := by
  intro T hT D hD x hx
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.smooth
  obtain ⟨_, hpos⟩ := (tale_covering_condition_iff T.stratum_inclusion T.boundary).1 hT.tale_covering_3
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).elim_2
  obtain ⟨i, hi, d_is_integral⟩ := List.mem_iff_getElem.1 hD
  cases hai : a i with
  | none =>
      refine absurd hx (support_avoid_open_with_trivial_ideal D U ?_ x hxU)
      rw [← d_is_integral]
      exact hnone i hi hai
  | some t =>
      obtain ⟨V, m', hxV, hVU', hV, -⟩ := smooth_point_has_local_etale_chart_in_given_open T.stratum_inclusion x U hxU
      have h_mul_le_12 : ideal_sheaf_data_restrict D U = c.pullback_ideal {t} := by
        rw [← d_is_integral]
        exact hsome i hi t hai
      have h_ideal_restrict_eq : ideal_sheaf_data_restrict D V = (c.restrict_embedding_to_smaller_subalgebra hVU').pullback_ideal {t} :=
        section_restriction_compat hVU' c D {t} h_mul_le_12
      exact ideal_sheaf_data_order_eq_one_on_support T.stratum_inclusion hV
        (c.restrict_embedding_to_smaller_subalgebra hVU') t D h_ideal_restrict_eq x hxV hx

theorem boundary_stratum_smooth : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((sup_ideal_from_list T.boundary J).subschemeι ≫ T.stratum_inclusion) := by
  classical
  intro T hT J
  refine smooth_subscheme_local_section (p := T.stratum_inclusion) (sup_ideal_from_list T.boundary J) ?_
  intro x hx
  obtain ⟨_, hpos⟩ := (tale_covering_condition_iff T.stratum_inclusion T.boundary).1 hT.tale_covering_3
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).elim_2
  have hle : ∀ j ∈ J, T.boundary.get j ≤ sup_ideal_from_list T.boundary J := by
    intro j hj
    rw [sup_ideal_from_list_unfold]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => T.boundary.get j) j hj
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [mem_support_iff_stalk_ne_top]
    intro hcon
    have h2 := stalk_ideal_monotone (hle j hj) x
    rw [hcon] at h2
    exact (mem_support_iff_stalk_ne_top _ _).1 hx (top_le_iff.1 h2)
  have h_index_exists : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    cases haj : a (j : ℕ) with
    | none =>
        refine absurd (hxj j hj)
          (support_avoid_open_with_trivial_ideal _ U ?_ x hxU)
        rw [List.get_eq_getElem]
        exact hnone (j : ℕ) j.isLt haj
    | some t => exact ⟨t, rfl⟩
  refine ⟨U, hxU, m, c, J.biUnion (fun j => (a (j : ℕ)).toFinset), ?_⟩
  have h1 : ideal_sheaf_data_restrict (sup_ideal_from_list T.boundary J) U
      = ⨆ j ∈ J, ideal_sheaf_data_restrict (T.boundary.get j) U := by
    rw [sup_ideal_from_list_unfold]
    exact evaluation_commutes_with_finset_sup U (fun j => T.boundary.get j) J
  have h2 : c.pullback_ideal (J.biUnion (fun j => (a (j : ℕ)).toFinset))
      = ⨆ t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset), c.pullback_ideal {t} :=
    finset_sup_decomposition_ideal_sheaf_sup_decomposition_3 T.stratum_inclusion U m c _
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨t, ht⟩ := h_index_exists j hj
    have hres : ideal_sheaf_data_restrict (T.boundary.get j) U = c.pullback_ideal {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    have htS : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset) :=
      Finset.mem_biUnion.2 ⟨j, hj, by simp [ht]⟩
    rw [hres]
    exact le_iSup₂
      (f := fun t (_ : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset)) =>
        c.pullback_ideal ({t} : Finset (Fin m))) t htS
  · refine iSup_le fun t => iSup_le fun htS => ?_
    obtain ⟨j, hj, main_theorem_conjugation_vanishing⟩ := Finset.mem_biUnion.1 htS
    have ht : a (j : ℕ) = some t := Option.mem_def.1 (Option.mem_toFinset.1 main_theorem_conjugation_vanishing)
    have hres : ideal_sheaf_data_restrict (T.boundary.get j) U = c.pullback_ideal {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    rw [← hres]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => ideal_sheaf_data_restrict (T.boundary.get j) U) j hj

end ideal_sheaf_sup_decomposition

end ideal_sheaf_smooth_resolution

end

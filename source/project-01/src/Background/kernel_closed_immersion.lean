import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_resolution_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.divisor_cover_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ker_closed_immersion_step_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support) :
    AlgebraicGeometry.Scheme.Hom.ker (lifted_filtration_embedding ι s hres hno center_eq_comap_3 0) =
      (AlgebraicGeometry.Scheme.Hom.ker ι).comap
        (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).isoZero.hom := by
  have h1 : lifted_filtration_embedding ι s hres hno center_eq_comap_3 0 = s.isoZero.hom ≫ ι :=
    lifted_filtration_zero_morphism ι s hres hno center_eq_comap_3
  have h2 : (AlgebraicGeometry.Scheme.Hom.ker ι).comap
      (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker ι := by
    rw [lifted_filtration_iso_zero_refl]
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  rw [h1, h2]
  exact Scheme.Hom.ker_comp_of_isIso s.isoZero.hom ι

private theorem ker_closed_immersion_step_private {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι) :
    ∀ t : ℕ, t ≤ s.length →
      ∀ j_plus_one_le_t : j < ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).iterated_boundary_list E t).length,
        AlgebraicGeometry.Scheme.Hom.ker (lifted_filtration_embedding ι s hres hno center_eq_comap_3 t) =
          ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).iterated_boundary_list E t).get ⟨j, j_plus_one_le_t⟩ := by
  intro t
  induction t with
  | zero =>
      intro _ j_plus_one_le_t
      simp only [List.get_eq_getElem] at hE ⊢
      rw [ker_closed_immersion_step_zero]
      simp only [scheme_tower.iterated_boundary_list_zero, List.getElem_map, hE]
  | succ n ih =>
      intro hn j_plus_one_le_t
      have hn' : n < s.length := hn
      have hjn : j < ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).iterated_boundary_list E n).length := by
        rw [scheme_tower.iterated_boundary_list_length]; omega
      rw [lifted_filtration_kernel_formula ι s hres hno center_eq_comap_3 n hn', ih (le_of_lt hn') hjn]
      simp only [List.get_eq_getElem, scheme_tower.iterated_boundary_list_succ]
      rw [List.getElem_append_left (by simpa using hjn), List.getElem_map]

theorem ker_closed_immersion_step {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι)
    (t : ℕ) (ht : t ≤ s.length)
    (j_plus_one_le_t : j < ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).iterated_boundary_list E t).length) :
    AlgebraicGeometry.Scheme.Hom.ker (lifted_filtration_embedding ι s hres hno center_eq_comap_3 t) =
      ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).iterated_boundary_list E t).get ⟨j, j_plus_one_le_t⟩ :=
  ker_closed_immersion_step_private ι s hres hno center_eq_comap_3 E j hj hE t ht j_plus_one_le_t

namespace ideal_sheaf_boundary_tower

variable (hres : existence_of_factorization_through_closed_immersion.{u}) (hno : noetherian_preservation_prop.{u})

theorem ker_boundary_step_zero (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr 0) =
      (T.boundary.get ⟨j, hj⟩).comap (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).isoZero.hom := by
  have h0 := ker_closed_immersion_step_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  exact h0

theorem ker_boundary_step_zero_comap (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr 0) =
      ((T.boundary.get ⟨j, hj⟩).comap
          (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).isoZero.hom).comap
        ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).blowup_sequence_step 0) := by
  have h0 := ker_closed_immersion_step_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  have hA : (T.boundary.get ⟨j, hj⟩).comap
      (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  have hB : (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).blowup_sequence_step 0
      = (lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr).isoZero.hom := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq, scheme_tower.tower_object_map_eq,
      scheme_tower.dia_extend_map_zero]
    exact rfl
  rw [hA, hB]
  exact h0

theorem boundary_step_surjectivity (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (mult_bound_torsion : T.multiplicity_bound_torsion_data_pullback_tower) (finite_type_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length) (h_boundary_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (good_hypotheses_7 : (boundary_step_default T j hj).good_hypotheses)
    [AlgebraicGeometry.IsNoetherian T.scheme] (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary)
    (t : ℕ) (ht : t ≤ s.length) :
    ideal_sheaf_smooth_over_field ((extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).composed_projection t)
      (AlgebraicGeometry.Scheme.Hom.ker
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr t)) := by
  have j_plus_one_le_t : j < ((lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr).iterated_boundary_list T.boundary t).length := by
    rw [scheme_tower.iterated_boundary_list_length]; omega
  have htS : t ≤ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.length := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved]; exact ht
  have existence_of_differentiable_determinant_function : AlgebraicGeometry.Scheme.Hom.ker
      (lifted_filtration_embedding (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t) =
      ((lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr).iterated_boundary_list T.boundary t).get
          ⟨j, j_plus_one_le_t⟩ :=
    ker_closed_immersion_step (T.boundary.get ⟨j, hj⟩).subschemeι
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr T.boundary j hj
      (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _).symm t htS j_plus_one_le_t
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).boundary t =
      (lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr).iterated_boundary_list T.boundary t := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq, scheme_tower.boundary_eq_computed_boundary]
    exact rfl
  have intertwining_structured_decomposition_partition_3 : (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).length =
      s.toblowup_sequence.length := by
    have hh := lifted_filtration_length_eq (T.boundary.get ⟨j, hj⟩).subschemeι
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr
    rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved] at hh
    exact hh
  have threshold_hyp : t ≤ (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).toblowup_sequence.length := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, scheme_tower.tower_object_length_eq, intertwining_structured_decomposition_partition_3]
    exact ht
  have h_regular_embedding_2 := tower_with_ideal_data.tower_boundary_property generic_freeness_condition_holds hV
    (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds) t threshold_hyp
  have key : AlgebraicGeometry.Scheme.Hom.ker
      (lifted_filtration_embedding (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t) ∈
      (lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr).iterated_boundary_list T.boundary t := by
    rw [existence_of_differentiable_determinant_function]
    exact List.getElem_mem _
  have graded_eigenvector_fixed : AlgebraicGeometry.Scheme.Hom.ker
      (lifted_filtration_embedding (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t) ∈
      (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).boundary t := by
    rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    exact key
  exact ((tale_covering_condition_iff _ _).mp h_regular_embedding_2).1 _ graded_eigenvector_fixed

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end

import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.resolution_sheaf_data
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem construction_compatibility (hres : existence_of_factorization_through_closed_immersion.{u})
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (T : torsion_data.{u}) :
    (build_resolution_data hres).borel_apply_strict L j T =
      ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T (fun S _ => L S) j := by
  rw [borel_2.borel_apply_strict_eq]
  rfl

private theorem closed_immersion_support_nonempty {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsClosedImmersion f) (J : X.IdealSheafData)
    (h : ((J.support : Set ↥X)).Nonempty) :
    (((pushforward_ideal f J).support : Set ↥Y)).Nonempty := by
  have := hf
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ Set.range ⇑J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z, -⟩ := hmem
  refine ⟨(J.subschemeι ≫ f) z, ?_⟩
  rw [pushforward_ideal_unfold, Scheme.Hom.support_ker]
  exact subset_closure (Set.mem_range_self z)

theorem ideal_sheaf_boundary_tower.boundary_step_decomposition (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (T : torsion_data.{u})
    [IsNoetherian T.scheme]
    (hV : T.good_hypotheses) (hj : j < T.boundary.length) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (hcs : ideal_sheaf_vanishing_set T.ideal T.mult ≠ (∅ : Set ↥T.scheme)) :
    (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ ∧
        ∃ hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
            (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower.proper_subscheme_condition,
          ∃ h_tower_conditions : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)
                (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr).tower_conditions
              T.stratum_inclusion T.ideal T.mult T.boundary,
            ∀ main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)
                (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr).tower_conditions
              T.stratum_inclusion T.ideal T.mult T.boundary,
              ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T (fun S _ => L S) j =
                ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                    (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)
                    (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr).build_tower_object
                  T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data) ∨
      (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ ∧
        ∃ hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj),
          ∃ hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower.proper_subscheme_condition,
            ∃ h_tower_conditions : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                  (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
                  (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr)).tower_conditions
                T.stratum_inclusion T.ideal T.mult T.boundary,
              ∀ main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                  (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
                  (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr)).tower_conditions
                T.stratum_inclusion T.ideal T.mult T.boundary,
                ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T (fun S _ => L S) j =
                  ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                      (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                        (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                        (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
                        (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr)).build_tower_object
                    T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data) := by
  have vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
  by_cases morphism_evaluation_at_points : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤
  · have hvalid := second_deriv_bound.multiplicity_bound_3 T hV hO hD j hj morphism_evaluation_at_points
    have hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower.proper_subscheme_condition :=
      second_deriv_bound.h_condition_6 (ideal_sheaf_boundary_tower.boundary_step_default T j hj) hvalid hvalid.one_le_mult
        (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))
    refine Or.inl ⟨morphism_evaluation_at_points, hpr,
      second_deriv_bound.h_inductive_step_2 T hV hO hD j hj morphism_evaluation_at_points hvalid
        (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr, ?_⟩
    intro main_conjunction_third_group_holds
    exact ideal_sheaf_boundary_tower.eq_trivial_case hres
      noetherian_preservation_instance_exists T (fun S _ => L S) j hj hcs morphism_evaluation_at_points
      ⟨second_deriv_bound.recursive_step_dim_drops T hV vanishing_nonempty j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
        (ideal_sheaf_boundary_tower.boundary_comap_identity T), inferInstance⟩ hpr main_conjunction_third_group_holds
  · have hb := second_deriv_bound.boundary_divisor_property_ideal_sheaf_smooth_resolution_3 T hV j hj
    have hvalid := second_deriv_bound.ih_statement T hV hO hD j hj morphism_evaluation_at_points
    have hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower.proper_subscheme_condition :=
      second_deriv_bound.h_condition_6 (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj) hvalid hvalid.one_le_mult
        (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))
    refine Or.inr ⟨morphism_evaluation_at_points, hb, hpr,
      second_deriv_bound.resolution_inductive_claim T hV hO hD j hj morphism_evaluation_at_points hb hvalid
        (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr, ?_⟩
    intro main_conjunction_third_group_holds
    exact ideal_sheaf_boundary_tower.eq_nontrivial_case hres
      noetherian_preservation_instance_exists T (fun S _ => L S) j hj hcs morphism_evaluation_at_points hb
      ⟨second_deriv_bound.recursive_step_dim_drops T hV vanishing_nonempty j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
        (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj), inferInstance⟩ hpr main_conjunction_third_group_holds

theorem ideal_sheaf_boundary_tower.boundary_step_support_nonempty (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length) :
    ∀ i < (ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T
        (fun S _ => L S) j).length,
      (((ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T
          (fun S _ => L S) j).center i).support :
        Set ↥((ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T
          (fun S _ => L S) j).blowup_sequence_term i)).Nonempty := by
  have := ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
  by_cases hcs : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [ideal_sheaf_boundary_tower.boundary_empty_ideal_fallback hres noetherian_preservation_instance_exists T
      (fun S _ => L S) j hj hcs]
    intro i hi
    rw [empty_chain_length_zero] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · have vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases ideal_sheaf_boundary_tower.boundary_step_decomposition hres second_deriv_bound L j T hV hj hO hD hcs with
      ⟨morphism_evaluation_at_points, hpr, main_conjunction_third_group_holds, heq⟩ | ⟨morphism_evaluation_at_points, hb, hpr, main_conjunction_third_group_holds, heq⟩
    · have hvalid := second_deriv_bound.multiplicity_bound_3 T hV hO hD j hj morphism_evaluation_at_points
      have h_val_lt_one_5 : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).dim < n :=
        lt_of_lt_of_le (second_deriv_bound.recursive_step_dim_drops T hV vanishing_nonempty j hj
          (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)) hdim
      have hlen : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)
          (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr).length
          = (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).length := by
        have h := lifted_filtration_length_eq (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower
          hres noetherian_preservation_instance_exists hpr
        calc (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
              (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)
              (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr).length
            = (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
                (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower.length := h
          _ = (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).length :=
              deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved _
      rw [heq main_conjunction_third_group_holds]
      intro i hi
      rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, scheme_tower.tower_object_length_eq, hlen] at hi
      have cover_by_balls : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
            (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)
            (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr).center i
          = pushforward_ideal (lifted_filtration_embedding (T.boundary.get ⟨j, hj⟩).subschemeι
              (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
                (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower
              hres noetherian_preservation_instance_exists hpr i)
            ((L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).center i) := by
        have h := lifted_filtration_center_formula (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower
          hres noetherian_preservation_instance_exists hpr i
        simp only [deformation_data_ideal_sheaf_smooth_resolution.center_preserved] at h
        exact h
      simp only [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq, scheme_tower.tower_object_center_eq, cover_by_balls]
      exact closed_immersion_support_nonempty _
        (lifted_filtration_embedding_closed (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower
          hres noetherian_preservation_instance_exists hpr i) _
        (hL.center_nonempty (ideal_sheaf_boundary_tower.boundary_step_default T j hj) hvalid h_val_lt_one_5 i hi)
    · have hvalid := second_deriv_bound.ih_statement T hV hO hD j hj morphism_evaluation_at_points
      have h_val_lt_one_5 : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).dim < n :=
        lt_of_lt_of_le (second_deriv_bound.recursive_step_dim_drops T hV vanishing_nonempty j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)) hdim
      have hlen : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
          (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr).length
          = (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).length := by
        have h := lifted_filtration_length_eq (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower
          hres noetherian_preservation_instance_exists hpr
        calc (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr).length
            = (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
                (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower.length := h
          _ = (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).length :=
              deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved _
      rw [heq main_conjunction_third_group_holds]
      intro i hi
      rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, scheme_tower.tower_object_length_eq,
        scheme_tower.dia_extend_length, hlen] at hi
      simp only [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq, scheme_tower.tower_object_center_eq]
      cases i with
      | zero =>
        rw [scheme_tower.center_zero_eq_self]
        refine Set.nonempty_iff_ne_empty.mpr ?_
        intro hE
        exact morphism_evaluation_at_points ((Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr hE)
      | succ k =>
        rw [scheme_tower.center_succ_eq_d_center]
        have hk : k < (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).length := Nat.lt_of_succ_lt_succ hi
        have cover_by_balls : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr).center k
            = pushforward_ideal (lifted_filtration_embedding (T.boundary.get ⟨j, hj⟩).subschemeι
                (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
                  (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower
                hres noetherian_preservation_instance_exists hpr k)
              ((L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).center k) := by
          have h := lifted_filtration_center_formula (T.boundary.get ⟨j, hj⟩).subschemeι
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower
            hres noetherian_preservation_instance_exists hpr k
          simp only [deformation_data_ideal_sheaf_smooth_resolution.center_preserved] at h
          exact h
        rw [cover_by_balls]
        exact closed_immersion_support_nonempty _
          (lifted_filtration_embedding_closed (T.boundary.get ⟨j, hj⟩).subschemeι
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower
            hres noetherian_preservation_instance_exists hpr k) _
          (hL.center_nonempty (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj) hvalid h_val_lt_one_5 k hk)

theorem ideal_sheaf_boundary_tower.boundary_step_ideal_multiplicity_bound (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length) :
    ∀ i ≤ (ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T (fun S _ => L S) j).length,
      ∀ x : ↥((ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T
          (fun S _ => L S) j).blowup_sequence_term i),
        ideal_sheaf_order ((ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T
          (fun S _ => L S) j).ideal i) x ≤ (T.mult : ℕ∞) := by
  have := ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
  by_cases hcs : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [ideal_sheaf_boundary_tower.boundary_empty_ideal_fallback hres noetherian_preservation_instance_exists T
      (fun S _ => L S) j hj hcs]
    intro i hi x
    rw [empty_chain_length_zero] at hi
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := Nat.le_zero.mp hi
    subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have fiber_product_construction : (trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary).ideal 0
        = T.ideal := by
      rw [tower_with_ideal_data.derivation_closed_ideal_is_zero]
      exact Scheme.IdealSheafData.comap_id _
    rw [fiber_product_construction]
    exact (T.multiplicity_bound_iff.mp hO) x
  · rcases ideal_sheaf_boundary_tower.boundary_step_decomposition hres second_deriv_bound L j T hV hj hO hD hcs with
      ⟨morphism_evaluation_at_points, hpr, main_conjunction_third_group_holds, heq⟩ | ⟨morphism_evaluation_at_points, hb, hpr, main_conjunction_third_group_holds, heq⟩
    · have hvalid := second_deriv_bound.multiplicity_bound_3 T hV hO hD j hj morphism_evaluation_at_points
      have hlen : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)
          (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr).length
          = (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).length := by
        have h := lifted_filtration_length_eq (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower
          hres noetherian_preservation_instance_exists hpr
        calc (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
              (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)
              (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr).length
            = (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
                (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower.length := h
          _ = (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).length :=
              deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved _
      rw [heq main_conjunction_third_group_holds]
      intro i hi x
      rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, scheme_tower.tower_object_length_eq, hlen] at hi
      simp only [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, scheme_tower.tower_object_ideal_eq]
      exact second_deriv_bound.h_multiplicity_bound T hV hO hD j hj morphism_evaluation_at_points hvalid
        (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr i hi x
    · have hvalid := second_deriv_bound.ih_statement T hV hO hD j hj morphism_evaluation_at_points
      have hlen : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
          (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr).length
          = (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).length := by
        have h := lifted_filtration_length_eq (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower
          hres noetherian_preservation_instance_exists hpr
        calc (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr).length
            = (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
                (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower.length := h
          _ = (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).length :=
              deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved _
      rw [heq main_conjunction_third_group_holds]
      intro i hi x
      rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, scheme_tower.tower_object_length_eq,
        scheme_tower.dia_extend_length, hlen] at hi
      simp only [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, scheme_tower.tower_object_ideal_eq]
      exact second_deriv_bound.multiplicity_bound_2 T hV hO hD j hj morphism_evaluation_at_points hb hvalid
        (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr i hi x

theorem empty_ideal_set_gives_zero_length (hres : existence_of_factorization_through_closed_immersion.{u})
    (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
    (h_c_prime_2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (hcs : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ((build_resolution_data hres).borel_apply_strict L j T).length = 0 := by
  rw [construction_compatibility,
    ideal_sheaf_boundary_tower.boundary_empty_ideal_fallback hres noetherian_preservation_instance_exists T
      (fun S _ => L S) j hj hcs]
  exact empty_chain_length_zero T.stratum_inclusion T.ideal T.mult T.boundary

theorem alt_boundary_step_support_nonempty (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length) :
    ∀ i < ((build_resolution_data hres).borel_apply_strict L j T).length,
      ((((build_resolution_data hres).borel_apply_strict L j T).center i).support :
        Set ↥(((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_term i)).Nonempty := by
  rw [construction_compatibility]
  exact ideal_sheaf_boundary_tower.boundary_step_support_nonempty hres second_deriv_bound n L O hL j T hV hdim hO hD hj

theorem alt_boundary_step_ideal_multiplicity_bound (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length) :
    ∀ i ≤ ((build_resolution_data hres).borel_apply_strict L j T).length,
      ∀ x : ↥(((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_term i),
        ideal_sheaf_order (((build_resolution_data hres).borel_apply_strict L j T).ideal i) x ≤ (T.mult : ℕ∞) := by
  rw [construction_compatibility]
  exact ideal_sheaf_boundary_tower.boundary_step_ideal_multiplicity_bound hres second_deriv_bound n L j T hV hdim hO hD hj

end ideal_sheaf_smooth_resolution

end

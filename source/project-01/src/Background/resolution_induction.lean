import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.boundary_divisor_smooth
import Background.diagram_sequence_construction
import Background.krull_dim_subscheme
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.boundary_subscheme_smooth
import Background.ideal_sheaf_construction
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

structure resolution_induction_structure (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) : Prop where
  h_inductive_step_2 :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ →
            (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
                (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition),
                (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                      (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
                  T.stratum_inclusion T.ideal T.mult T.boundary
  resolution_inductive_claim :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
            ∀ (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme)
                (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
              (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
                  (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition),
                  (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                          (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).tower_conditions
                    T.stratum_inclusion T.ideal T.mult T.boundary
  ih_statement :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ → (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses
  h_multiplicity_bound :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ →
            (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
                (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition),
                ∀ i ≤ s.length,
                  ∀ (x : ↥((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                            (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).obj i)),
                    ideal_sheaf_order ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                          (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                          (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
                        T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  multiplicity_bound_2 :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
            ∀ (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme)
                (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
              (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
                  (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition),
                  ∀ i ≤ s.length + 1,
                    ∀ (x : ↥((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                                (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).obj i)),
                      ideal_sheaf_order ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
                          T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  locus_disjoint_kernel_support_inductive :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ →
            (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
                (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition),
                ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = ∅ →
                  ideal_sheaf_vanishing_set ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                                            (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                                            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
                        T.ideal T.mult s.length) T.mult ∩
                      ↑(AlgebraicGeometry.Scheme.Hom.ker
                          (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj
                            (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr s.length)).support = ∅
  locus_disjoint_kernel_support_extend :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
            ∀ (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme)
                (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
              (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
                  (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition),
                  ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = ∅ →
                    ideal_sheaf_vanishing_set ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                                              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                                                (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                                                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
                          T.ideal T.mult (s.length + 1)) T.mult ∩
                        (((AlgebraicGeometry.Scheme.Hom.ker
                            (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj
                              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr s.length)).support :
                          Set ↥((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr).obj s.length))) = ∅
  ih_statement_2 :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : scheme_tower S) (d' : scheme_tower S') (hc : d.proper_subscheme_condition) (hc' : d'.proper_subscheme_condition),
          stratification_lift ψ d'.to_sphereLike d.to_sphereLike →
            stratification_lift φ (lifted_filtration_ideal_sheaf_smooth_resolution σ' d' hres hno hc').to_sphereLike
              (lifted_filtration_ideal_sheaf_smooth_resolution σ d hres hno hc).to_sphereLike
  h_morphism_compat :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : scheme_tower S) (d' : scheme_tower S') (hc : d.proper_subscheme_condition) (hc' : d'.proper_subscheme_condition),
          morphism_respects_complexes ψ d'.to_sphereLike d.to_sphereLike →
            morphism_respects_complexes φ (lifted_filtration_ideal_sheaf_smooth_resolution σ' d' hres hno hc').to_sphereLike
              (lifted_filtration_ideal_sheaf_smooth_resolution σ d hres hno hc).to_sphereLike
  h_multiplicity_bound_4 :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ →
            (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
                (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition),
                ∀ i ≤ s.length,
                  ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                                               (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
                        T.ideal T.mult i).comap
                      (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                        (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr i) = s.ideal i
  multiplicity_bound :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
            ∀ (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme)
                (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
              (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
                  (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition),
                  ∀ i ≤ s.length,
                    ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                                   (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj
                                     (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                                     (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
                          T.ideal T.mult (i + 1)).comap
                        (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj
                          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                          (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr i) = s.ideal i
  good_hypotheses_11 :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
        (T.map_graded_complex L f).good_hypotheses →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hj' : j < (T.map_graded_complex L f).boundary.length),
            ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.map_graded_complex L f) j hj' =
              (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap
                (CategoryTheory.Limits.pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
  good_hypotheses_implies :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Y : AlgebraicGeometry.Scheme.{u})
        (q : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        CategoryTheory.CategoryStruct.comp h T.stratum_inclusion = q →
          (T.pullback_structure Y q h).good_hypotheses →
            ∀ (j : ℕ) (hj : j < T.boundary.length)
              (hj' : j < (T.pullback_structure Y q h).boundary.length),
              ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.pullback_structure Y q h) j hj' =
                (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h
  boundary_ideal_trivial_at_multiplicity_one :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (j : ℕ) (hj : j < T.boundary.length)
        (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData),
        T.mult = 1 →
          (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
                (CategoryTheory.CategoryStruct.comp (T.boundary.get ⟨j, hj⟩).subschemeι
                  T.stratum_inclusion) J
                (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
                  (T.boundary.eraseIdx j))).good_hypotheses →
            T.ideal = pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J →
              ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤

theorem resolution_induction_structure.resolution_structure_implies_resolution {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} (h : resolution_induction_structure hres hno) :
    resolution_inductive_hypothesis_ideal_sheaf_smooth_resolution hres hno :=
  { torsion_mult_bound := fun T hV _ j hj =>
      boundary_divisor_ideal_factorization T hV j hj
    h_inductive_step_2 := h.h_inductive_step_2
    resolution_inductive_claim := h.resolution_inductive_claim
    boundary_divisor_property_ideal_sheaf_smooth_resolution_3 := fun T hV j hj => boundary_divisor_property_ideal_sheaf_smooth_resolution_3 T hV j hj
    multiplicity_bound_3 := fun T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points =>
      ideal_sheaf_boundary_tower.boundary_element_has_property T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points
    ih_statement := h.ih_statement
    h_multiplicity_bound := h.h_multiplicity_bound
    multiplicity_bound_2 := h.multiplicity_bound_2
    locus_disjoint_kernel_support_inductive := h.locus_disjoint_kernel_support_inductive
    locus_disjoint_kernel_support_extend := h.locus_disjoint_kernel_support_extend
    ih_statement_2 := h.ih_statement_2
    h_morphism_compat := h.h_morphism_compat
    h_multiplicity_bound_4 := h.h_multiplicity_bound_4
    multiplicity_bound := h.multiplicity_bound
    good_hypotheses_11 := h.good_hypotheses_11
    good_hypotheses_implies := h.good_hypotheses_implies
    boundary_ideal_trivial_at_multiplicity_one := h.boundary_ideal_trivial_at_multiplicity_one
    good_hypotheses_6 := fun T hV j hj => boundary_divisor_smooth_composition T hV j hj
    boundary_divisor_property_ideal_sheaf_smooth_resolution_2 := fun T hV j hj => boundary_divisor_property_ideal_sheaf_smooth_resolution_2 T hV j hj
    ih_3 := fun T hV j hj => boundary_component_support_subset_mult_locus T hV j hj }

end ideal_sheaf_smooth_resolution

end

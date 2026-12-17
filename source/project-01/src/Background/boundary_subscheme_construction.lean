import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.diagram_sequence_construction
import Background.boundary_resolution
import Background.ideal_sheaf_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

noncomputable abbrev boundary_step_default (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    torsion_data.{u} :=
  substitute_boundary_subscheme T j hj (ideal_comap_identity T) (boundary_comap_identity T)

noncomputable abbrev boundary_step_with_provided_data (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    torsion_data.{u} :=
  substitute_boundary_subscheme T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)

theorem scheme_is_noetherian_ideal_sheaf_boundary_tower (T : torsion_data.{u}) (hV : T.good_hypotheses) :
    AlgebraicGeometry.IsNoetherian T.scheme :=
  hV.noetherian_scheme_from_condition

noncomputable def boundary_subscheme_construction (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    scheme_tower T.scheme :=
  lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr

noncomputable def boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (n : ℕ) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.obj n ⟶
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj n :=
  lifted_filtration_embedding (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr n

theorem boundary_subscheme_center_identity (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (n : ℕ) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n =
      pushforward_ideal (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr n) (s.center n) := by
  exact lifted_filtration_center_formula (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr n

theorem boundary_morphism_is_closed_immersion
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr n) := by
  exact lifted_filtration_embedding_closed (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr n

theorem boundary_subscheme_length_preserved (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).length = s.length := by
  exact lifted_filtration_length_eq (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr

end ideal_sheaf_boundary_tower

structure resolution_inductive_conditions (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) : Prop where
  torsion_mult_bound : ∀ (T : torsion_data.{u}), T.good_hypotheses → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal
  h_inductive_step_2 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition),
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary
  resolution_inductive_claim : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
      ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
      (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition),
        (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary
  boundary_divisor_property_ideal_sheaf_smooth_resolution_3 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
  recursive_step_dim_drops : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty →
    ∀ (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
      (E₀ : List T.scheme.IdealSheafData),
      (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim
  multiplicity_bound_3 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses
  ih_statement : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ → (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses
  h_multiplicity_bound : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).obj i),
          ideal_sheaf_order ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  multiplicity_bound_2 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
      ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
      (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).obj i),
          ideal_sheaf_order ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  locus_disjoint_kernel_support_inductive : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition),
        ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = (∅ : Set ↥(s.blowup_sequence_term s.length)) →
        (ideal_sheaf_vanishing_set ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj
                (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr
                s.length)).support :
              Set ↥((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).obj s.length))) = ∅
  locus_disjoint_kernel_support_extend : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
      ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
      (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition),
        ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = (∅ : Set ↥(s.blowup_sequence_term s.length)) →
        (ideal_sheaf_vanishing_set ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                  (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj
                (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr
                s.length)).support :
              Set ↥((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr).obj s.length))) = ∅
  h_condition_6 : ∀ (T : torsion_data.{u}), T.good_hypotheses → 1 ≤ T.mult → ∀ s : T.ultrafilter_limit_homomorphism,
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition
  ih_statement_2 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : scheme_tower S) (d' : scheme_tower S') (hc : d.proper_subscheme_condition)
        (hc' : d'.proper_subscheme_condition),
        stratification_lift ψ d'.to_sphereLike d.to_sphereLike →
        stratification_lift φ (lifted_filtration_ideal_sheaf_smooth_resolution σ' d' hres hno hc').to_sphereLike
          (lifted_filtration_ideal_sheaf_smooth_resolution σ d hres hno hc).to_sphereLike
  h_morphism_compat : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : scheme_tower S) (d' : scheme_tower S') (hc : d.proper_subscheme_condition)
        (hc' : d'.proper_subscheme_condition),
        morphism_respects_complexes ψ d'.to_sphereLike d.to_sphereLike →
        morphism_respects_complexes φ (lifted_filtration_ideal_sheaf_smooth_resolution σ' d' hres hno hc').to_sphereLike
          (lifted_filtration_ideal_sheaf_smooth_resolution σ d hres hno hc).to_sphereLike
  h_multiplicity_bound_4 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (i : ℕ),
        i ≤ s.length →
        ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i).comap
            (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr i) = s.ideal i
  multiplicity_bound : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
      ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
      (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (i : ℕ),
        i ≤ s.length →
        ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult
              (i + 1)).comap
            (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr i) = s.ideal i
  good_hypotheses_11 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.map_graded_complex L f).good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.map_graded_complex L f).boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.map_graded_complex L f) j hj' =
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap
          (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
  good_hypotheses_implies : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      (T.pullback_structure Y q h).good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.pullback_structure Y q h).boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.pullback_structure Y q h) j hj' =
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h
  boundary_ideal_trivial_at_multiplicity_one : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).good_hypotheses →
      T.ideal = pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J →
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤
  boundary_connected_component_open : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
        connectedComponent x ⊆
          ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}
  good_hypotheses_6 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).subschemeι ≫ T.stratum_inclusion)
  boundary_divisor_property_ideal_sheaf_smooth_resolution_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      locally_generated_by_chart T.stratum_inclusion (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.boundary
  ih_3 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme)) ⊆
        ideal_sheaf_vanishing_set T.ideal T.mult

end ideal_sheaf_smooth_resolution

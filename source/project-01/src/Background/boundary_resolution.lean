import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.diagram_sequence_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

noncomputable abbrev ideal_comap_identity (T : torsion_data.{u}) : T.scheme.IdealSheafData :=
  T.ideal.comap (𝟙 T.scheme)

noncomputable abbrev boundary_comap_identity (T : torsion_data.{u}) : List T.scheme.IdealSheafData :=
  T.boundary.map (fun D => D.comap (𝟙 T.scheme))

@[simp]
theorem boundary_comap_identity_eq_self (T : torsion_data.{u}) : boundary_comap_identity T = T.boundary := by
  simp [boundary_comap_identity]

noncomputable abbrev restricted_ideal_at_boundary_j (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  scale_lattice_mod_M ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.mult

noncomputable abbrev restricted_boundary_at_j (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List T.scheme.IdealSheafData :=
  (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
      (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) ++
    [ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)]

noncomputable def resolution_at_boundary_j (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (hdn : (substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim ∧ AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdn.1)).toscheme_tower.proper_subscheme_condition) :
    scheme_tower T.scheme :=
  letI := hdn.2
  lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdn.1)).toscheme_tower
    hres hno hpr

theorem boundary_j_kernel_of_open_connected (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  boundary_ideal_sheaf_open_case T j hj h

theorem boundary_j_top_when_not_open (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ :=
  boundary_ideal_sheaf_not_open_case T j hj h

theorem eq_trivial_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : ideal_sheaf_vanishing_set T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (hdn : (substitute_boundary_subscheme T j hj (ideal_comap_identity T) (boundary_comap_identity T)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (alg (substitute_boundary_subscheme T j hj (ideal_comap_identity T)
      (boundary_comap_identity T)) hdn.1)).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (resolution_at_boundary_j hres hno T alg j hj (ideal_comap_identity T) (boundary_comap_identity T) hdn hpr).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    hensel_derivative_val_one_factorization hres hno T alg j =
      ((resolution_at_boundary_j hres hno T alg j hj (ideal_comap_identity T) (boundary_comap_identity T) hdn hpr).build_tower_object
        T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data := by
  have := hdn.2
  refine (boundary_step_top_case hres hno T alg j hj hcs morphism_evaluation_at_points).trans ?_
  exact recursive_step_success_case hres hno T alg j hj (ideal_comap_identity T) (boundary_comap_identity T) id
    hdn.1 hpr main_conjunction_third_group_holds

theorem eq_nontrivial_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : ideal_sheaf_vanishing_set T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (hdn : (substitute_boundary_subscheme T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (alg (substitute_boundary_subscheme T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj))
        hdn.1)).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (resolution_at_boundary_j hres hno T alg j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)
          hdn hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    hensel_derivative_val_one_factorization hres hno T alg j =
      ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
          (resolution_at_boundary_j hres hno T alg j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)
            hdn hpr)).build_tower_object
        T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data := by
  have := hdn.2
  refine (boundary_step_nontrivial_saturated_case hres hno T alg j hj hcs morphism_evaluation_at_points hb).trans ?_
  exact recursive_step_success_case hres hno T alg j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)
    (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb) hdn.1 hpr main_conjunction_third_group_holds

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

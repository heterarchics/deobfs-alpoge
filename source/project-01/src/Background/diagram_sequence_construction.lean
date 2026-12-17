import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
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

namespace scheme_tower

def dia_seq_obj {X : Scheme.{u}} (d : scheme_tower X) : ℕ → Scheme.{u}
  | 0 => X
  | (n + 1) => d.obj n

def dia_seq_map {X : Scheme.{u}} (d : scheme_tower X) :
    (i : ℕ) → d.dia_seq_obj (i + 1) ⟶ d.dia_seq_obj i
  | 0 => d.isoZero.hom
  | (n + 1) => d.map n

def dia_seq_ideal {X : Scheme.{u}} (d : scheme_tower X) (Z : X.IdealSheafData) :
    (i : ℕ) → (d.dia_seq_obj i).IdealSheafData
  | 0 => Z
  | (n + 1) => d.center n

theorem dia_seq_ideal_condition {X : Scheme.{u}} (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (d : scheme_tower X) (i : ℕ) (hi : i < d.length + 1) :
    normalized_blowup (d.dia_seq_map i) (d.dia_seq_ideal Z i) := by
  cases i with
  | zero =>
      have h := morphism_evaluation_at_points.admissible_composed_with_iso d.isoZero
      rw [Category.comp_id] at h
      exact h
  | succ n =>
      exact d.blowup_map n (by omega)

def dia_extend {X : Scheme.{u}} (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z)
    (d : scheme_tower X) : scheme_tower X where
  length := d.length + 1
  obj := d.dia_seq_obj
  map := d.dia_seq_map
  isoZero := Iso.refl X
  center := d.dia_seq_ideal Z
  blowup_map := fun i hi => dia_seq_ideal_condition Z morphism_evaluation_at_points d i hi

section h_section_48

variable {X : Scheme.{u}} (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (d : scheme_tower X)

@[simp] theorem dia_extend_length : (dia_extend Z morphism_evaluation_at_points d).length = d.length + 1 := rfl

@[simp] theorem dia_extend_obj_zero : (dia_extend Z morphism_evaluation_at_points d).obj 0 = X := rfl

@[simp] theorem dia_extend_obj_succ (n : ℕ) : (dia_extend Z morphism_evaluation_at_points d).obj (n + 1) = d.obj n := rfl

@[simp] theorem dia_extend_map_zero : (dia_extend Z morphism_evaluation_at_points d).map 0 = d.isoZero.hom := rfl

@[simp] theorem dia_extend_map_succ (n : ℕ) : (dia_extend Z morphism_evaluation_at_points d).map (n + 1) = d.map n := rfl

@[simp] theorem dia_extend_iso_zero : (dia_extend Z morphism_evaluation_at_points d).isoZero = Iso.refl X := rfl

@[simp] theorem center_zero_eq_self : (dia_extend Z morphism_evaluation_at_points d).center 0 = Z := rfl

@[simp] theorem center_succ_eq_d_center (n : ℕ) : (dia_extend Z morphism_evaluation_at_points d).center (n + 1) = d.center n := rfl

end h_section_48

def proper_subscheme_condition {S : Scheme.{u}} (d : scheme_tower S) : Prop :=
  ∀ i, i < d.length → ∀ W ∈ irreducibleComponents ↥(d.obj i),
    ¬ W ⊆ ((d.center i).support : Set ↥(d.obj i))

end scheme_tower

namespace ideal_sheaf_boundary_tower

def boundary_good_component_set (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}

noncomputable def boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  if h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult} then
    Scheme.Hom.ker
      (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
          ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
              connectedComponent x ⊆
                ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}, h⟩ ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι)
  else ⊤

theorem boundary_ideal_sheaf_open_case (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) := dif_pos h

theorem boundary_ideal_sheaf_not_open_case (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ := by
  exact dif_neg h

noncomputable def substitute_boundary_subscheme (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) : torsion_data.{u} :=
  T.subst (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion)
    (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    (((E₀.eraseIdx j).take (T.boundary.length - 1)).map
      (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))

noncomputable def subset_lemma (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : scheme_tower T.scheme → scheme_tower T.scheme) : T.ultrafilter_limit_homomorphism :=
  if hdn : (substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme then
    letI := hdn.2
    if hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdn.1)).toscheme_tower.proper_subscheme_condition then
      if main_conjunction_third_group_holds : (pre (lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdn.1)).toscheme_tower
          hres hno hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary then
        ((pre (lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdn.1)).toscheme_tower
            hres hno hpr)).build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data
      else trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary
    else trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary
  else trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary

theorem recursive_step_success_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : scheme_tower T.scheme → scheme_tower T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdim)).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (pre (lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdim)).toscheme_tower
        hres hno hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    subset_lemma hres hno T alg j hj I₀ E₀ pre =
      ((pre (lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdim)).toscheme_tower
          hres hno hpr)).build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data := by
  have h1 : (substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_pos main_conjunction_third_group_holds))

theorem recursive_step_dim_failure (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : scheme_tower T.scheme → scheme_tower T.scheme)
    (h : ¬ ((substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)) :
    subset_lemma hres hno T alg j hj I₀ E₀ pre =
      trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary := by
  unfold subset_lemma
  exact dif_neg h

theorem recursive_step_properness_failure (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : scheme_tower T.scheme → scheme_tower T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim)
    (hpr : ¬ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdim)).toscheme_tower.proper_subscheme_condition) :
    subset_lemma hres hno T alg j hj I₀ E₀ pre =
      trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary := by
  have hdn : (substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  have h_destructured_3 : ¬ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdn.1)).toscheme_tower.proper_subscheme_condition := hpr
  unfold subset_lemma
  rw [dif_pos hdn, dif_neg h_destructured_3]

theorem recursive_step_boundary_check_failure (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : scheme_tower T.scheme → scheme_tower T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdim)).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : ¬ (pre (lifted_filtration_ideal_sheaf_smooth_resolution (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (alg (substitute_boundary_subscheme T j hj I₀ E₀) hdim)).toscheme_tower
        hres hno hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    subset_lemma hres hno T alg j hj I₀ E₀ pre =
      trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary := by
  have h1 : (substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_neg main_conjunction_third_group_holds))

noncomputable def hensel_derivative_val_one_factorization (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) : T.ultrafilter_limit_homomorphism :=
  if hj : j < T.boundary.length then
    if ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme) then
      trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary
    else
      if boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ then
        subset_lemma hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
          (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id
      else
        if hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) then
          subset_lemma hres hno T alg j hj
            (scale_lattice_mod_M ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
              (ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.mult)
            ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
                (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) ++
              [ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)])
            (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb)
        else trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary
  else trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary

theorem boundary_out_of_range_fallback (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ)
    (hj : ¬ j < T.boundary.length) :
    hensel_derivative_val_one_factorization hres hno T alg j = trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary := by
  unfold hensel_derivative_val_one_factorization
  exact dif_neg hj

theorem boundary_empty_ideal_fallback (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    hensel_derivative_val_one_factorization hres hno T alg j = trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary := by
  unfold hensel_derivative_val_one_factorization
  rw [dif_pos hj, if_pos hcs]

theorem boundary_step_top_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : ideal_sheaf_vanishing_set T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤) :
    hensel_derivative_val_one_factorization hres hno T alg j =
      subset_lemma hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
        (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id := by
  unfold hensel_derivative_val_one_factorization
  rw [dif_pos hj, if_neg hcs, if_pos morphism_evaluation_at_points]

theorem boundary_step_nontrivial_saturated_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : ideal_sheaf_vanishing_set T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤) (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) :
    hensel_derivative_val_one_factorization hres hno T alg j =
      subset_lemma hres hno T alg j hj
        (scale_lattice_mod_M ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
          (ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.mult)
        ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
            (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) ++
          [ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)])
        (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb) := by
  unfold hensel_derivative_val_one_factorization
  rw [dif_pos hj, if_neg hcs, if_neg morphism_evaluation_at_points, dif_pos hb]

theorem boundary_step_nontrivial_nonsaturated_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : ideal_sheaf_vanishing_set T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤) (hb : ¬ normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) :
    hensel_derivative_val_one_factorization hres hno T alg j = trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary := by
  unfold hensel_derivative_val_one_factorization
  rw [dif_pos hj, if_neg hcs, if_neg morphism_evaluation_at_points, dif_neg hb]

noncomputable def boundary_induction_step (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) : T.ultrafilter_limit_homomorphism :=
  hensel_derivative_val_one_factorization hres hno T alg j

theorem boundary_induction_step_unfold (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    (alg : ∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) (j : ℕ) :
    boundary_induction_step hres hno T alg j = hensel_derivative_val_one_factorization hres hno T alg j := rfl

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

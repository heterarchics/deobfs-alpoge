module
public import Proofs.variety_diff_form_growth

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

attribute [local instance] MvPolynomial.gradedAlgebra

instance proj_scheme_is_integral : IsIntegral proj_scheme := proj_bivariate_polynomials_integral

instance proj_to_spec_is_proper_kahler_differential_scheme_theory_2 : IsProper proj_to_spec_map_kahler_differential_scheme_theory := main_theorem_kahler_differential_scheme_theory

instance smooth_relative_dim_one_instance : SmoothOfRelativeDimension 1 proj_to_spec_map_kahler_differential_scheme_theory := main_morphism_smooth_rel_dim_1

instance nonempty_fiber_zero_instance : Nonempty (basic_open_of_variable 0) := all_chambers_nonempty 0

noncomputable def coordinate_pair : Fin 2 → proj_scheme.functionField :=
  ![1, function_field_element_from_localization]

noncomputable def affine_open_cover (b : Fin 2) : proj_scheme.affineOpens :=
  ⟨basic_open_of_variable b, Proj.isAffineOpen_basicOpen _ _ (variable_in_degree_one_kahler_differential_scheme_theory b) one_pos⟩

private lemma distinguished_element_formally_rational_at_one_kahler_differential_scheme_theory_3 (x : proj_scheme) : formally_rational_at_point x 1 :=
  ⟨1, map_one _⟩

private lemma adjoin_insert_one_eq_adjoin_kahler_differential_scheme_theory {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

noncomputable def instance_kahler_differential_scheme_theory_2 : V_structure ℚ where
  X := proj_scheme
  toBase := proj_to_spec_map_kahler_differential_scheme_theory
  dim := 1
  algebra := function_field_algebra_structure
  algebraMap_eq := rfl
  M := 1
  coord := coordinate_pair
  elem_map_nonzero i := by
    have ht : (function_field_element_from_localization : proj_scheme.functionField) ≠ 0 := distinguished_element_nonzero_main_result
    fin_cases i
    · simp [coordinate_pair]
    · simpa [coordinate_pair] using ht
  base_change_index := affine_open_cover
  mem_local_ring_iff_aeval b x := by
    fin_cases b
    · refine (main_result_holds_2 x).1.trans ?_
      simp [Fin.forall_fin_two, coordinate_pair, distinguished_element_formally_rational_at_one_kahler_differential_scheme_theory_3]
    · have ht : (function_field_element_from_localization : proj_scheme.functionField) ≠ 0 := distinguished_element_nonzero_main_result
      refine (main_result_holds_2 x).2.trans ?_
      simp [Fin.forall_fin_two, coordinate_pair, distinguished_element_formally_rational_at_one_kahler_differential_scheme_theory_3, div_self ht]
  teichmuller_cover x := (projective_scheme_covered_by_two_chambers x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  formal_rationality_iff b y := by
    let _ := function_field_algebra_structure
    have ht : (function_field_element_from_localization : proj_scheme.functionField) ≠ 0 := distinguished_element_nonzero_main_result
    fin_cases b
    · refine (main_result_15 y).1.trans ?_
      have : (Set.range fun i => coordinate_pair i / coordinate_pair 0) =
          insert 1 {function_field_element_from_localization} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, coordinate_pair, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, adjoin_insert_one_eq_adjoin_kahler_differential_scheme_theory]
    · refine (main_result_15 y).2.trans ?_
      have : (Set.range fun i => coordinate_pair i / coordinate_pair 1) =
          insert 1 {function_field_element_from_localization⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, coordinate_pair, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, adjoin_insert_one_eq_adjoin_kahler_differential_scheme_theory]

section

attribute [-instance] V_structure.adjoinRoot_charZero

noncomputable abbrev second_coordinate_kahler_differential_scheme_theory : instance_kahler_differential_scheme_theory_2.K :=
  instance_kahler_differential_scheme_theory_2.coord 1

noncomputable def cubic_polynomial_kahler_differential_scheme_theory : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  X 0 * X 1 * (X 1 - X 0)

noncomputable def zero_locus_closed_set : TopologicalSpace.Closeds proj_scheme :=
  ⟨ProjectiveSpectrum.zeroLocus homogeneous_submodule_fin2 {X 0 * X 1 * (X 1 - X 0)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

noncomputable def vanishing_ideal_sheaf_data : proj_scheme.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal zero_locus_closed_set

noncomputable def evaluate_polynomial_at_coordinates (b : Fin 2) : instance_kahler_differential_scheme_theory_2.K :=
  aeval (fun i => instance_kahler_differential_scheme_theory_2.coord i / instance_kahler_differential_scheme_theory_2.coord b)
    (cubic_polynomial_kahler_differential_scheme_theory.map (algebraMap (𝓞 ℚ) ℚ))

noncomputable def kaehler_differential_section :
    Fin 2 → ⋀[instance_kahler_differential_scheme_theory_2.K]^instance_kahler_differential_scheme_theory_2.dim
      Ω[instance_kahler_differential_scheme_theory_2.K⁄ℚ] :=
  ![exteriorPower.ιMulti _ _ fun _ => (second_coordinate_kahler_differential_scheme_theory * (second_coordinate_kahler_differential_scheme_theory - 1))⁻¹ •
      KaehlerDifferential.D ℚ instance_kahler_differential_scheme_theory_2.K second_coordinate_kahler_differential_scheme_theory,
    exteriorPower.ιMulti _ _ fun _ => (second_coordinate_kahler_differential_scheme_theory - 1)⁻¹ •
      KaehlerDifferential.D ℚ instance_kahler_differential_scheme_theory_2.K second_coordinate_kahler_differential_scheme_theory]

end

end bounded_height_framework.V.extended_scheme_height_properties

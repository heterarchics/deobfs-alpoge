module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial V_structure

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def function_field_coordinate_pair [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)] :
    Fin 2 → proj_scheme.functionField :=
  ![1, function_field_element_from_localization]

private lemma distinguished_element_formally_rational_at_one_kahler_differential_scheme_theory_3 [IsIntegral proj_scheme] (x : proj_scheme) :
    formally_rational_at_point x 1 :=
  ⟨1, map_one _⟩

private lemma adjoin_insert_one_eq_adjoin_kahler_differential_scheme_theory {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

private noncomputable def smooth_relative_dim_one_cover [IsIntegral proj_scheme] [IsProper proj_to_spec_map_kahler_differential_scheme_theory]
    [SmoothOfRelativeDimension 1 proj_to_spec_map_kahler_differential_scheme_theory] [Nonempty (basic_open_of_variable 0)]
    (kernel_nonzero : distinguished_element_nonzero) (hcov : proj_covered_by_two_chambers) (hmem : chamber_membership_characterization)
    (hreg : adjoin_characterization_of_chambers) : V_structure ℚ where
  X := proj_scheme
  toBase := proj_to_spec_map_kahler_differential_scheme_theory
  dim := 1
  algebra := function_field_algebra_structure
  algebraMap_eq := rfl
  M := 1
  coord := function_field_coordinate_pair
  elem_map_nonzero i := by
    fin_cases i
    · simp [function_field_coordinate_pair]
    · simpa [function_field_coordinate_pair] using kernel_nonzero
  base_change_index i := ⟨basic_open_of_variable i, Proj.isAffineOpen_basicOpen _ _ (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos⟩
  mem_local_ring_iff_aeval b x := by
    fin_cases b
    · refine (hmem x).1.trans ?_
      simp [Fin.forall_fin_two, function_field_coordinate_pair, distinguished_element_formally_rational_at_one_kahler_differential_scheme_theory_3]
    · have ht : (function_field_element_from_localization : proj_scheme.functionField) ≠ 0 := kernel_nonzero
      refine (hmem x).2.trans ?_
      simp [Fin.forall_fin_two, function_field_coordinate_pair, distinguished_element_formally_rational_at_one_kahler_differential_scheme_theory_3, div_self ht]
  teichmuller_cover x := (hcov x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  formal_rationality_iff b y := by
    let _ := function_field_algebra_structure
    have ht : (function_field_element_from_localization : proj_scheme.functionField) ≠ 0 := kernel_nonzero
    fin_cases b
    · refine (hreg y).1.trans ?_
      have : (Set.range fun i => function_field_coordinate_pair i / function_field_coordinate_pair 0) = insert 1 {function_field_element_from_localization} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, function_field_coordinate_pair, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, adjoin_insert_one_eq_adjoin_kahler_differential_scheme_theory]
    · refine (hreg y).2.trans ?_
      have : (Set.range fun i => function_field_coordinate_pair i / function_field_coordinate_pair 1) = insert 1 {function_field_element_from_localization⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, function_field_coordinate_pair, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, adjoin_insert_one_eq_adjoin_kahler_differential_scheme_theory]

private lemma exterior_power_d_inverse_identity {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) :
    (1 / t) ^ 2 • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) =
      -exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, map_neg, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti,
    Derivation.leibniz_inv]
  simp [one_div]

section

attribute [-instance] V_structure.adjoinRoot_charZero

variable [IsIntegral proj_scheme] [IsProper proj_to_spec_map_kahler_differential_scheme_theory] [SmoothOfRelativeDimension 1 proj_to_spec_map_kahler_differential_scheme_theory]
  [Nonempty (basic_open_of_variable 0)] (kernel_nonzero : distinguished_element_nonzero) (hcov : proj_covered_by_two_chambers)
  (hmem : chamber_membership_characterization) (hreg : adjoin_characterization_of_chambers)

private lemma coord_zero_is_one : (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).coord 0 = 1 := rfl

private lemma coord_one_equals :
    (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).coord 1 = function_field_element_from_localization := rfl

private noncomputable def row_add_scaled :
    ⋀[(smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).K]^(smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).dim
      Ω[(smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).K⁄ℚ] :=
  exteriorPower.ιMulti (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).K 1
    fun _ => KaehlerDifferential.D ℚ (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).K function_field_element_from_localization

private lemma exterior_power_generator_nonzero (hdiff : kaehler_differential_nonzero) :
    row_add_scaled kernel_nonzero hcov hmem hreg ≠ 0 := by
  intro h
  apply hdiff
  have := congrArg (exteriorPower.oneEquiv (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).K
    Ω[(smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).K⁄ℚ]) h
  dsimp only [row_add_scaled] at this
  rw [exteriorPower.oneEquiv_ιMulti] at this
  exact this.trans (LinearEquiv.map_zero _)

private lemma exterior_power_generator_satisfies_condition :
    (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).ideal_sheaf_vanishing_condition ⊤ 2 (row_add_scaled kernel_nonzero hcov hmem hreg) := by
  intro x
  rcases hcov x with hx | hx
  · obtain ⟨s, hs⟩ : formally_rational_at_point (X := (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).X) x function_field_element_from_localization :=
      (hmem x).1.1 hx
    refine ⟨0, hx, (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).base_change_index 0, hx, 1, by simp, 1, fun _ => 1,
      fun _ _ => s, ?_⟩
    simp only [coord_zero_is_one, hs, Finset.univ_unique, Finset.sum_singleton, map_one,
      one_mul, div_one, one_pow]
    rfl
  · obtain ⟨s, hs⟩ : formally_rational_at_point (X := (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).X) x function_field_element_from_localization⁻¹ :=
      (hmem x).2.1 hx
    refine ⟨1, hx, (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).base_change_index 1, hx, 1, by simp, 1, fun _ => -1,
      fun _ _ => s, ?_⟩
    simp only [coord_zero_is_one, coord_one_equals, hs, Finset.univ_unique,
      Finset.sum_singleton, map_one, one_mul, map_neg, neg_smul, one_smul]
    exact exterior_power_d_inverse_identity (k := ℚ) (K := (smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg).K) function_field_element_from_localization

end

theorem main_implication_chain_conclusion_kahler_differential_scheme_theory : main_implication_chain_kahler_differential_scheme_theory := by
  intro intro_hypothesis_11 log_height_div hsmooth hnon hcov kernel_nonzero hmem hreg hdiff existence_special_eigenvector
  have : IsIntegral proj_scheme := intro_hypothesis_11
  have : IsProper proj_to_spec_map_kahler_differential_scheme_theory := log_height_div
  have : SmoothOfRelativeDimension 1 proj_to_spec_map_kahler_differential_scheme_theory := hsmooth
  have : Nonempty (basic_open_of_variable 0) := hnon 0
  obtain ⟨pt, iso, hiso⟩ := existence_special_eigenvector
  exact ⟨smooth_relative_dim_one_cover kernel_nonzero hcov hmem hreg, rfl, ⟨⟨pt, iso, hiso⟩⟩, row_add_scaled kernel_nonzero hcov hmem hreg,
    exterior_power_generator_nonzero kernel_nonzero hcov hmem hreg hdiff, exterior_power_generator_satisfies_condition kernel_nonzero hcov hmem hreg⟩

end bounded_height_framework.V.extended_scheme_height_properties

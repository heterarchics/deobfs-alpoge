module

public import Proofs.height_volume_scaling
public import Proofs.quadratic_form_energy_2
public import Proofs.lattice_projection_contraction
public import Proofs.resultant_ring_map

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

open Classical in
def one_point_zmod_to_int (g : Matrix (Fin 2) (Fin 2) K) : OnePoint K :=
  if g 0 0 = 0 then OnePoint.infty else OnePoint.some (-(g 0 1) / g 0 0)

theorem first_row_orthogonality (g : Matrix (Fin 2) (Fin 2) K) :
    g 0 0 * (def_height_bounds_and_constructions_3 (one_point_zmod_to_int g)).1 + g 0 1 * (def_height_bounds_and_constructions_3 (one_point_zmod_to_int g)).2 = 0 := by
  unfold one_point_zmod_to_int
  by_cases h : g 0 0 = 0
  · rw [if_pos h]
    simp [def_height_bounds_and_constructions_3, h]
  · rw [if_neg h]
    simp only [def_height_bounds_and_constructions_3, OnePoint.elim_some]
    field_simp
    ring

private theorem one_point_coord_nonzero (s : OnePoint K) : def_height_bounds_and_constructions_3 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [def_height_bounds_and_constructions_3]
  | coe a => simp [def_height_bounds_and_constructions_3]

theorem row_span_exists {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∃ a : K, matrix_from_fin3 (one_point_zmod_to_int g) 0 = a • g 0 := by
  unfold one_point_zmod_to_int
  by_cases h : g 0 0 = 0
  · have height_zero_one_bound_2 : g 0 1 ≠ 0 := by
      intro h1
      apply hg
      rw [Matrix.det_fin_two, h, h1]
      ring
    refine ⟨(g 0 1)⁻¹, ?_⟩
    rw [if_pos h]
    ext j
    fin_cases j <;> simp [matrix_from_fin3, h, height_zero_one_bound_2]
  · refine ⟨(g 0 0)⁻¹, ?_⟩
    rw [if_neg h]
    ext j
    fin_cases j <;> simp [matrix_from_fin3, h] <;> field_simp

theorem injective_matrix_family {k : ℕ} (D : matrix_step_function_data_structure M k) : Function.Injective fun v => one_point_zmod_to_int (D.g v) := by
  intro v w hvw
  by_contra kernel_nonzero_2
  apply D.reduced_matrix_construction kernel_nonzero_2
  have h1 := first_row_orthogonality (D.g v)
  have h2 := first_row_orthogonality (D.g w)
  simp only at hvw
  rw [← hvw] at h2
  have existence_special_eigenvector := one_point_coord_nonzero (one_point_zmod_to_int (D.g v))
  have e1 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (def_height_bounds_and_constructions_3 (one_point_zmod_to_int (D.g v))).1 = 0 := by
    linear_combination D.g w 0 1 * h1 - D.g v 0 1 * h2
  have e2 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (def_height_bounds_and_constructions_3 (one_point_zmod_to_int (D.g v))).2 = 0 := by
    linear_combination D.g v 0 0 * h2 - D.g w 0 0 * h1
  by_cases hp1 : (def_height_bounds_and_constructions_3 (one_point_zmod_to_int (D.g v))).1 = 0
  · have hp2 : (def_height_bounds_and_constructions_3 (one_point_zmod_to_int (D.g v))).2 ≠ 0 := fun h => existence_special_eigenvector (Prod.ext hp1 h)
    have := (mul_eq_zero.1 e2).resolve_right hp2
    linear_combination this
  · have := (mul_eq_zero.1 e1).resolve_right hp1
    linear_combination this

theorem cochain_invariance_under (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.lipschitz_extension (matrix_from_fin3 (one_point_zmod_to_int g)) z = c.lipschitz_extension g z := by
  obtain ⟨a, ha⟩ := row_span_exists hg
  have hg' : (matrix_from_fin3 (one_point_zmod_to_int g)).det ≠ 0 := by
    rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]
    exact one_ne_zero
  have reduce_polynomial_identity_to_S : ∀ t, (c.step t).lipschitz_extension (matrix_from_fin3 (one_point_zmod_to_int g)) z = (c.step t).lipschitz_extension g z := fun t =>
    integral_element_structure.beta_invariant_under_column_scaling hg (c.step t) hg' ha z
  simp only [step_function_structure_matrix_step_filtration_foundations.lipschitz_extension, reduce_polynomial_identity_to_S]

theorem down_zero_is_id (Λ : chain_threshold_structure K) (s : OnePoint K) : Λ.tensor_decomposition_full 0 s = s := by
  induction s using OnePoint.rec <;> rfl

theorem cochain_determined_by_step {c c' : step_function_structure_matrix_step_filtration_foundations M} (h : c.step = c'.step) : c = c' := by
  cases c
  cases c'
  simp only at h
  subst h
  rfl

end additive_combinatorics_sieve

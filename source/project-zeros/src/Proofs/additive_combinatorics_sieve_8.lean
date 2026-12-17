module

public import Proofs.matrix_step_invariance
public import Proofs.sieve_mass_height_bound
public import Proofs.field_extension_coefficients
public import Proofs.step_function_transforms
public import Proofs.step_projection_volume
public import Proofs.submodule_coloring_predicate
public import Proofs.step_function_degree_bounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

def extend_with_rank_data (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (R : Fin k → ℕ) (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (R v)) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k where
  g := E.g
  det := E.det
  reduced_matrix_construction := E.reduced_matrix_construction
  z := E.z
  R := R
  int := h

theorem extend_preserves_rank_extension_step_decomposition (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (R : Fin k → ℕ) (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (R v))
    (h₀ : E.twisted_all_steps_in_complement (0, 1)) : (extend_with_rank_data E R h).support_pair (0, 1) = E.support_pair (0, 1) := by
  have h₀' : (extend_with_rank_data E R h).twisted_all_steps_in_complement (0, 1) := h₀
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ h₀', ← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ h₀]
  have key := matrix_step_filtration_foundations.shift_under_embedding E.tomatrix_step_function_data_structure (extend_with_rank_data E R h) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [extend_with_rank_data]⟩) (fun v => by simp [extend_with_rank_data])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : ℚ), (1 : ℚ)) 1 one_ne_zero
  simpa using key

theorem extend_equals (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (n * s v)) (e : ℕ) :
    (extend_with_rank_data E (fun v => n * s v) h).step_infimum_submodule e = sub_infimum E s n e := by
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_infimum_submodule, sub_infimum, sub_step, extend_with_rank_data]
  push_cast
  rfl


theorem step_equals_submodule_map (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (n * s v)) (j : ℕ) :
    (E.support_pair (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : ℚ), (1 : ℚ)) (j + 1)) (sub_infimum E s n (j + 1)) := by
  have h₀' : (extend_with_rank_data E (fun v => n * s v) h).twisted_all_steps_in_complement (0, 1) := h₀
  have key := matrix_submodule_construction.step_as_level_map (extend_with_rank_data E (fun v => n * s v) h) h₀' j
  rw [extend_preserves_rank_extension_step_decomposition E _ h h₀, extend_equals] at key
  have h_matrix_eq : ((extend_with_rank_data E (fun v => n * s v) h).total_rank_sum : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, extend_with_rank_data, Finset.mul_sum]
  rw [h_matrix_eq] at key
  exact key

theorem step_map_shifted_identity (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : bounded_antitone_word E s W) {N : ℕ} (hN : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : ℚ), (1 : ℚ)) e) (sub_infimum E s ((N : ℤ) - t) e) =
        (E.support_pair (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (step_equals_submodule_map E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have boolean_component_weight := sub_map_shift_invariance E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at boolean_component_weight
    rw [← boolean_component_weight, ih (by omega)]
    congr 1
    push_cast
    ring

theorem integrality_of_special_element (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) : A.finite_step_range_condition (E.support_pair (0, 1)) :=
  matroid_structure_entropy_decomposition_determinant_3.field_element_property E.tomatrix_step_function_data_structure E.fin ((0 : ℚ), (1 : ℚ))

theorem divisibility_of_special_element (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (m * s v)) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.support_pair (0, 1)) (m * ∑ v, s v) := by
  have key := matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity (extend_with_rank_data E (fun v => m * s v) hm) (p := ((0 : ℚ), (1 : ℚ)))
    (by simp)
  have h₀' : (extend_with_rank_data E (fun v => m * s v) hm).twisted_all_steps_in_complement (0, 1) := h₀
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ h₀', extend_preserves_rank_extension_step_decomposition E _ hm h₀] at key
  have h_matrix_eq : (extend_with_rank_data E (fun v => m * s v) hm).total_rank_sum = m * ∑ v, s v := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, extend_with_rank_data, Finset.mul_sum]
  rwa [h_matrix_eq] at key

theorem degree_as_negated_step_sum (d : entropy_structure A) {y : A.M.F} (hy : A.finite_step_range_condition y) {R : ℕ} (hR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    d.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  rw [← d.trivial_equals_D, d.height_as_finite_sum_of_step (matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv A) hy hR]
  simp [d.trivial_degree_equals_deg]

end additive_combinatorics_sieve

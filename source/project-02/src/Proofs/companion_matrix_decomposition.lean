import Proofs.degree_submodule_bound

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations Polynomial

namespace degree_increment_bound

variable {K : Type} [Field K]

def fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem map_equiv_mul_symm_eq_one (e : ℕ) : equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e).symm * equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem map_equiv_symm_mul_eq_one (e : ℕ) : equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e) * equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem matrix_decomposition_right (e : ℕ) :
    matrix_map_int_to_ring K (left_inclusion_matrix Unit (Fin e)) * equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e) = pair_to_monomial_matrix ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, left_inclusion_matrix, equivalence_permutation_matrix, fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition, pair_to_monomial_matrix, matrix_map_int_to_ring]

theorem matrix_decomposition_left (e : ℕ) :
    equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e).symm * matrix_map_int_to_ring K (right_inclusion_matrix Unit (Fin e)) = bidiagonal_matrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, right_inclusion_matrix, equivalence_permutation_matrix, fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition, bidiagonal_matrix, matrix_map_int_to_ring, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem companion_matrix_coeff (a : K) (n : ℕ) (i j : Fin n) :
    matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [matrix_to_companion_matrix, matrix_row_to_poly, upper_triangular_unipotent_matrix_degree_bound_main_assembly]

theorem companion_matrix_inverse (a : K) (n : ℕ) :
    matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n * matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-a)) n = 1 := by
  rw [← charpoly_mul_reversal, ← charpoly_one_x n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]

theorem unit_mul_neg_unit_eq_one_companion_matrix_decomposition (a : K) (n : ℕ) :
    matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-a)) n * matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n = 1 := by
  simpa using companion_matrix_inverse (-a) n

theorem unit_succ_mul_triv_eq_triv_mul_unit (a : K) (e : ℕ) :
    matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) (e + 1) * bidiagonal_matrix (1 : K) 0 e = bidiagonal_matrix 1 a e * matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) e := by
  ext i j
  have total_coeff_degree : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) (e + 1) * bidiagonal_matrix (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [companion_matrix_coeff, bidiagonal_matrix]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [bidiagonal_matrix, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) total_coeff_degree, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [companion_matrix_coeff, binary_fn_equals_poly_fn, poly_shift_matrix, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end degree_increment_bound

open degree_increment_bound

theorem is_degree_bound_main_assembly_2 : degree_increment_bound := by
  intro A k E s hs e
  have hσ : ∀ n, to_polynomial (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) n) = matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly (s : A.F)) n := by
    intro n
    rw [to_polynomial, charpoly_map_commute]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]
  have h_submodule_closure : ∀ n, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection n) := fun n => (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) n n).2
  have submodule_closure_map : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (mapped_subgroup_via_unipotent E s (e + 1)) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ (h_submodule_closure _)
  have h_submodule_closure_2 : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e))) :=
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ submodule_closure_map
  have h_k_g_snd := A.dg.cut _ h_submodule_closure_2
  have hasFDeriv_re_of_hasDerivAt := A.dg.reindex (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e) _ submodule_closure_map
  have h_measure_bound_2 : 0 ≤ A.B.power_ring_hom (left_inclusion_matrix Unit (Fin e)) ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have frame_condition : ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e))).map (matrix_map_int_to_ring A.F (left_inclusion_matrix Unit (Fin e))) =
      (E.atom_collection (e + 1)).map (pair_to_monomial_matrix ((s : A.F), 1) (e + 1)) := by
    rw [mapped_subgroup_via_unipotent, hσ, matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, matrix_decomposition_right, matrix_map_vec_mul]
    simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]
  have hoff : E.twisted_all_steps_in_complement (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e))).reindex_T (matrix_map_int_to_ring A.F (right_inclusion_matrix Unit (Fin e))) =
      mapped_subgroup_via_unipotent E s e := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (map_equiv_symm_mul_eq_one e) (map_equiv_mul_symm_eq_one e), matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap,
      matrix_decomposition_left, mapped_subgroup_via_unipotent, mapped_subgroup_via_unipotent, hσ, hσ,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (companion_matrix_inverse _ _) (unit_mul_neg_unit_eq_one_companion_matrix_decomposition _ _),
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (companion_matrix_inverse _ _) (unit_mul_neg_unit_eq_one_companion_matrix_decomposition _ _),
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, unit_succ_mul_triv_eq_triv_mul_unit, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matrix_step_filtration_foundations.matrix_step_function_data_structure.succ_valuation_identity _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hasFDeriv_re_of_hasDerivAt, frame_condition, homogeneous_lift_valuation_coefficient_matrix_encoding, hcard] at h_k_g_snd
  unfold masking_structure.degree_2
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

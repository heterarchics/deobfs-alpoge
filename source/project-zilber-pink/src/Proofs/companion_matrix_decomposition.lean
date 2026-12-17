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

theorem inverse_mul_is_one (e : ℕ) : equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e) * equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem vandermonde_map_mul (e : ℕ) :
    matrix_map_int_to_ring K (left_inclusion_matrix Unit (Fin e)) * equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e) = row_vector_from_pair ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, left_inclusion_matrix, equivalence_permutation_matrix, fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition, row_vector_from_pair, matrix_map_int_to_ring]

theorem symm_map_vandermonde (e : ℕ) :
    equivalence_permutation_matrix K (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e).symm * matrix_map_int_to_ring K (right_inclusion_matrix Unit (Fin e)) = bidiagonal_matrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, right_inclusion_matrix, equivalence_permutation_matrix, fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition, bidiagonal_matrix, matrix_map_int_to_ring, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem companion_matrix_coeff (a : K) (n : ℕ) (i j : Fin n) :
    left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [left_J_negation, matrix_row_to_poly, upper_triangular_unipotent_matrix_degree_bound_main_assembly]

theorem companion_matrix_inverse (a : K) (n : ℕ) :
    left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n * left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-a)) n = 1 := by
  rw [← mul_anti, ← matrix_fn_identity n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]

theorem unit_mul_neg_unit_eq_one_companion_matrix_decomposition (a : K) (n : ℕ) :
    left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly (-a)) n * left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) n = 1 := by
  simpa using companion_matrix_inverse (-a) n

theorem unit_succ_mul_triv_eq_triv_mul_unit (a : K) (e : ℕ) :
    left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) (e + 1) * bidiagonal_matrix (1 : K) 0 e = bidiagonal_matrix 1 a e * left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) e := by
  ext i j
  have total_coeff_degree : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly a) (e + 1) * bidiagonal_matrix (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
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
  rw [companion_matrix_coeff, linear_poly_trunc_eq, poly_coeff_matrix_matrix_step_filtration_foundations, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end degree_increment_bound

open degree_increment_bound

theorem is_degree_bound_main_assembly_2 : degree_increment_bound := by
  intro A k E s hs e
  have hσ : ∀ n, quotient_alg_hom_cyclotomic_quotient_ring_construction (left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) n) = left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly (s : A.F)) n := by
    intro n
    rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_fn_commutes_with_map]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]
  have h_submodule_closure_2 : ∀ n, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection n) := fun n => (E.unit_step_membership (fun v => (E.fin v).2) n n).2
  have submodule_closure_map : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (mapped_subgroup_via_unipotent E s (e + 1)) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (h_submodule_closure_2 _)
  have h_submodule_closure_3 : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e))) :=
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ submodule_closure_map
  have h_k_g_snd := A.dg.cut _ h_submodule_closure_3
  have hasFDeriv_re_of_hasDerivAt := A.dg.reindex (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e) _ submodule_closure_map
  have h_measure_bound_3 : 0 ≤ A.B.delta_i (left_inclusion_matrix Unit (Fin e)) ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have frame_condition : ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e))).map (matrix_map_int_to_ring A.F (left_inclusion_matrix Unit (Fin e))) =
      (E.atom_collection (e + 1)).map (row_vector_from_pair ((s : A.F), 1) (e + 1)) := by
    rw [mapped_subgroup_via_unipotent, hσ, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, vandermonde_map_mul, matrix_map_vec_mul]
    simp [upper_triangular_unipotent_matrix_degree_bound_main_assembly]
  have hoff : E.bounded_prime_predicate (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ((mapped_subgroup_via_unipotent E s (e + 1)).map (equivalence_permutation_matrix A.F (fin_succ_equiv_unit_sum_fin_companion_matrix_decomposition e))).preimage_2 (matrix_map_int_to_ring A.F (right_inclusion_matrix Unit (Fin e))) =
      mapped_subgroup_via_unipotent E s e := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (inverse_mul_is_one e) (map_equiv_mul_symm_eq_one e), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
      symm_map_vandermonde, mapped_subgroup_via_unipotent, mapped_subgroup_via_unipotent, hσ, hσ,
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (companion_matrix_inverse _ _) (unit_mul_neg_unit_eq_one_companion_matrix_decomposition _ _),
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (companion_matrix_inverse _ _) (unit_mul_neg_unit_eq_one_companion_matrix_decomposition _ _),
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, unit_succ_mul_triv_eq_triv_mul_unit, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matrix_step_filtration_foundations.matrix_step_function_data_structure.distance_increment_step_pair _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hasFDeriv_re_of_hasDerivAt, frame_condition, homogeneous_lift_valuation_coefficient_matrix_encoding, hcard] at h_k_g_snd
  unfold masking_structure.degree_2
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

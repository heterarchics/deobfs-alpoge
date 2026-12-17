import Proofs.sieve_nonzero_edge_count

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace edge_count_sum_formula

theorem ceiling_interval_characterization {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem step_function_interval_decomposition (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : A.F × A.F} (hp : E.bounded_prime_predicate p) (a : ℝ) :
    A.degree_2 ((E.box_sum_over_finite_set p).step a) = ∑ j ∈ Finset.range (2 * E.is_real_vector),
      (Set.Ioc ((E.is_real_vector : ℝ) - j - 1) (E.is_real_vector - j)).indicator
        (fun _ => A.degree_2 ((E.atom_collection (j + 1)).map (row_vector_from_pair p (j + 1)))) a := by
  rw [E.step_map_divisor_eval hp]
  simp only [Set.indicator_apply, ceiling_interval_characterization]
  have hidx : E.property_R_monotone_with_params a = ((E.is_real_vector : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.property_R_monotone_with_params a = e at hidx ⊢
  by_cases h1 : (E.is_real_vector : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty (E.atom_collection 0) ⊥, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3,
      A.algebraic_independence_from_number_field]
  by_cases h2 : ⌈a⌉ ≤ -(E.is_real_vector : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.mapped_module_is_top_large_e hp (by omega), A.degree_top_eq_zero_height_and_prime_bounds_2]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]

end edge_count_sum_formula

open edge_count_sum_formula in
theorem edge_count_sum_formula_public : edge_count_sum_formula := by
  intro A k E p hp
  rw [masking_structure.D, funext (step_function_interval_decomposition A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

import Proofs.degree_submodule_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace log_det_and_density_bounds

theorem det_one_matrix_entry_lower_bound {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ matrix_max_abs_entry t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold matrix_max_abs_entry at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem sqrt_2 {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.computable_with_exp_bound}
    (hs : ∀ v, s ≠ N v) : C.E.twisted_all_steps_in_complement ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.valuation_eventually_max v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max, C.E.cast v, C.degree_shifted_map v, matrix_map_int_to_ring, shear_update_and_product_bounds.pair_index_to_nat, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem sum_bound_log_two (step : degree_bound_main_assembly.degree_increment_bound) (zero : degree_bound_main_assembly.degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2) {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k)
    (s : A.computable_with_exp_bound) (hp : E.twisted_all_steps_in_complement ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.degree_2 ((E.atom_collection (j + 1)).map (pair_to_monomial_matrix ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (degree_bound_main_assembly.mapped_subgroup_via_unipotent E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_one_plus_two_x_le_two_x {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end log_det_and_density_bounds

open log_det_and_density_bounds in
theorem main_implication_solution_height_bound : degree_bound_main_assembly.sieve_nonzero_property → degree_bound_main_assembly.edge_count_sum_formula → degree_bound_main_assembly.degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2 → degree_bound_main_assembly.degree_increment_bound →
    degree_bound_main_assembly.degree_map_lower_bound → degree_bound_main_assembly.degree_lower_bound_with_prime_correction → log_det_and_density_bounds := by
  intro fiber sum zero step taylor indicator_nnreal_module_map_teichmuller A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := sqrt_2 C hs
  have hR : C.E.total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, C.range]
  have hx : (C.E.total_rank_sum : ℝ) = k * R := by exact_mod_cast hR
  rw [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.depth_nonnegative (C.approximation_step_frobenius_approximation_convergence v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.total_rank_sum with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, error_term_bound_sieve_bilinear_intersection_axioms, hk]
    simpa using hD
  · have telescoping_sum_difference_matrix_determinant_abel_summation := sum_bound_log_two step zero C.E s hp (2 * C.E.total_rank_sum)
    have hw : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (C.E.atom_collection (2 * C.E.total_rank_sum)) :=
      (C.E.unit_set_membership_of_bounds (fun v => (C.E.fin v).2) (2 * C.E.total_rank_sum) (2 * C.E.total_rank_sum)).2
    have binomial_matrix_filtration_bounds_and_binomial_weights := taylor A s (2 * C.E.total_rank_sum) (C.E.atom_collection (2 * C.E.total_rank_sum)) hw
    have iterated_derivation_tensor_map := indicator_nnreal_module_map_teichmuller A C.E (2 * C.E.total_rank_sum) ∅ h1 (by omega)
    simp only [C.approximation_step_frobenius_approximation_convergence, C.H_eq_via_subtype, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at iterated_derivation_tensor_map
    unfold degree_bound_main_assembly.mapped_subgroup_via_unipotent at telescoping_sum_difference_matrix_determinant_abel_summation
    push_cast at telescoping_sum_difference_matrix_determinant_abel_summation binomial_matrix_filtration_bounds_and_binomial_weights iterated_derivation_tensor_map
    rw [hx] at telescoping_sum_difference_matrix_determinant_abel_summation binomial_matrix_filtration_bounds_and_binomial_weights iterated_derivation_tensor_map
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra kernel_nonzero
      rw [not_nonempty_iff] at kernel_nonzero
      simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (det_one_matrix_entry_lower_bound (C.E.one v)).trans (C.H_eq_via_subtype ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have linear_le_tower := Real.log_two_gt_d9
    have nonvanishing_log_representation := log_one_plus_two_x_le_two_x (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold error_term_bound_sieve_bilinear_intersection_axioms
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

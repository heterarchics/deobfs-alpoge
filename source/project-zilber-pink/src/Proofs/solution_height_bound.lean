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

theorem identity_lift_in_equivalence_class {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2}
    (hs : ∀ v, s ≠ N v) : C.E.bounded_prime_predicate ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.linear_combination_of_evaluations v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, C.E.cast v, C.parameterized_level_map v, matrix_map_int_to_ring, shear_update_and_product_bounds.negated_fin_embedding, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem sum_bound_log_two (step : degree_bound_main_assembly.degree_increment_bound) (zero : degree_bound_main_assembly.degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2) {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k)
    (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hp : E.bounded_prime_predicate ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.degree_2 ((E.atom_collection (j + 1)).map (row_vector_from_pair ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (degree_bound_main_assembly.mapped_subgroup_via_unipotent E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_one_plus_u_bound {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end log_det_and_density_bounds

open log_det_and_density_bounds in
theorem main_implication_solution_height_bound : degree_bound_main_assembly.sieve_nonzero_property → degree_bound_main_assembly.edge_count_sum_formula → degree_bound_main_assembly.degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2 → degree_bound_main_assembly.degree_increment_bound →
    degree_bound_main_assembly.degree_map_lower_bound → degree_bound_main_assembly.degree_lower_bound_with_prime_correction → log_det_and_density_bounds := by
  intro fiber sum zero step taylor indicator_nnreal_module_map_teichmuller A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := identity_lift_in_equivalence_class C hs
  have hR : C.E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]
  have hx : (C.E.is_real_vector : ℝ) = k * R := by exact_mod_cast hR
  rw [masking_structure.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.D_nonneg_witness_weighted_valuation (C.scaled_ker_projection v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.is_real_vector with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, error_term_bound_sieve_bilinear_intersection_axioms, hk]
    simpa using hD
  · have polynomial_vanishing_bound_instance := sum_bound_log_two step zero C.E s hp (2 * C.E.is_real_vector)
    have hw : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (C.E.atom_collection (2 * C.E.is_real_vector)) :=
      (C.E.unit_step_membership (fun v => (C.E.fin v).2) (2 * C.E.is_real_vector) (2 * C.E.is_real_vector)).2
    have epsilon_difference_divisibility := taylor A s (2 * C.E.is_real_vector) (C.E.atom_collection (2 * C.E.is_real_vector)) hw
    have gl_int_to_matrix_R := indicator_nnreal_module_map_teichmuller A C.E (2 * C.E.is_real_vector) ∅ h1 (by omega)
    simp only [C.scaled_ker_projection, C.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gl_int_to_matrix_R
    unfold degree_bound_main_assembly.mapped_subgroup_via_unipotent at polynomial_vanishing_bound_instance
    push_cast at polynomial_vanishing_bound_instance epsilon_difference_divisibility gl_int_to_matrix_R
    rw [hx] at polynomial_vanishing_bound_instance epsilon_difference_divisibility gl_int_to_matrix_R
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra kernel_nonzero
      rw [not_nonempty_iff] at kernel_nonzero
      simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (det_one_matrix_entry_lower_bound (C.E.one v)).trans (C.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have linear_le_tower := Real.log_two_gt_d9
    have nonvanishing_log_representation := log_one_plus_u_bound (by linarith : (0 : ℝ) ≤ k * R)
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

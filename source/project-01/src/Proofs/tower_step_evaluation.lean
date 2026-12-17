import Proofs.degree_filtration_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace prime_sum_degree_bound

theorem tower_step_preserves_membership (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem ev_zero_base_case (F : Type) [Field F] (e : ℕ) : matrix_map_int_to_ring F (padic_matrix_height_bounds.ev 0 e) = pair_to_monomial_matrix ((0 : F), 1) e := by
  ext k i
  simp [pair_to_monomial_matrix]

theorem ev_one_base_case (F : Type) [Field F] (e : ℕ) : matrix_map_int_to_ring F (padic_matrix_height_bounds.rename_succ_mul_X0_degree e) = bidiagonal_matrix (1 : F) 0 e := by
  ext i j
  simp [bidiagonal_matrix]

theorem tower_step_intersection_formula (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (h₀ : E.exists_nonvanishing_homogeneous (0, 1)) (e : ℕ) :
    E.atom_collection (e + 1) ⊓ (⊥ : A.M.Sub Unit).reindex_T (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 (e + 1))) =
      (E.atom_collection e).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.rename_succ_mul_X0_degree e)) := by
  have off : E.exists_nonvanishing_homogeneous (0, -1) := ⟨by simp, fun v => by simpa [matrix_step_function_data_structure.linear_map_preserves_reduction] using h₀.2 v⟩
  rw [ev_zero_base_case, ev_one_base_case, pair_kernel_is_line (by simp), neg_zero, ← E.succ_valuation_identity off e, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_comap,
    inf_comm]

theorem tower_step_map_shift (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (h₀ : E.exists_nonvanishing_homogeneous (0, 1)) (e : ℕ) :
    (E.atom_collection (e + 1)).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 (e + 1))) = (E.ef (0, 1)).step ((E.is_real_vector : ℝ) - e) := by
  have hidx : E.top_index ((E.is_real_vector : ℝ) - e) = e + 1 := by
    show ((E.is_real_vector : ℤ) - ⌈(E.is_real_vector : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.is_real_vector : ℝ) - e⌉ = (E.is_real_vector : ℤ) - e := by
      rw [show (E.is_real_vector : ℝ) - e = (((E.is_real_vector : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_map_divisor_eval h₀, hidx, ev_zero_base_case]

end prime_sum_degree_bound

open prime_sum_degree_bound in
theorem tower_module_composition : ∀ (_ : degree_subadditivity_under_map) (_ : matrix_product_submodule_recovery), prime_sum_degree_bound := by
  intro transfer_equiv hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal * Real.log ℓ ≤
      A.B.moment_matrix (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (padic_matrix_height_bounds.ev 0 (e + 1)) _ (tower_step_preserves_membership A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := transfer_equiv A _ (tower_step_preserves_membership A E (e + 1))
  have h₂ := hMul A _ (tower_step_preserves_membership A E e)
  rw [tower_step_intersection_formula A E h₀, tower_step_map_shift A E h₀] at h₁
  have h₄ : entropy_bound_m (e + 1 + 1) ≤ entropy_bound_m (2 * e + 2) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  have h₅ : entropy_bound_m (2 * e + 1) ≤ entropy_bound_m (2 * e + 2) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  unfold masking_structure.degree_2
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

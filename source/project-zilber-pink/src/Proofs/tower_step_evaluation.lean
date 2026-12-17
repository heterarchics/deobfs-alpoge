import Proofs.degree_filtration_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace prime_sum_degree_bound

theorem tower_step_preserves_membership (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_step_membership (fun v => (E.fin v).2) e e).2

theorem ev_zero_base_case (F : Type) [Field F] (e : ℕ) : matrix_map_int_to_ring F (padic_matrix_height_bounds.ev 0 e) = row_vector_from_pair ((0 : F), 1) e := by
  ext k i
  simp [row_vector_from_pair]

theorem ev_one_base_case (F : Type) [Field F] (e : ℕ) : matrix_map_int_to_ring F (padic_matrix_height_bounds.matrix_succ_pred_embedding e) = bidiagonal_matrix (1 : F) 0 e := by
  ext i j
  simp [bidiagonal_matrix]

theorem tower_step_intersection_formula (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (h₀ : E.bounded_prime_predicate (0, 1)) (e : ℕ) :
    E.atom_collection (e + 1) ⊓ (⊥ : A.M.Sub Unit).preimage_2 (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 (e + 1))) =
      (E.atom_collection e).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.matrix_succ_pred_embedding e)) := by
  have off : E.bounded_prime_predicate (0, -1) := ⟨by simp, fun v => by simpa [matrix_step_function_data_structure.linear_combination_of_evaluations] using h₀.2 v⟩
  rw [ev_zero_base_case, ev_one_base_case, submodule_orthogonal_complement_eq_map (by simp), neg_zero, ← E.distance_increment_step_pair off e, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow,
    inf_comm]

theorem tower_step_map_shift (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (h₀ : E.bounded_prime_predicate (0, 1)) (e : ℕ) :
    (E.atom_collection (e + 1)).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 (e + 1))) = (E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - e) := by
  have hidx : E.property_R_monotone_with_params ((E.is_real_vector : ℝ) - e) = e + 1 := by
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
      A.B.delta_i (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (padic_matrix_height_bounds.ev 0 (e + 1)) _ (tower_step_preserves_membership A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := transfer_equiv A _ (tower_step_preserves_membership A E (e + 1))
  have h₂ := hMul A _ (tower_step_preserves_membership A E e)
  rw [tower_step_intersection_formula A E h₀, tower_step_map_shift A E h₀] at h₁
  have h₄ : entropy_bound_m (e + 1 + 1) ≤ entropy_bound_m (2 * e + 2) := entropy_bound_m_is_monotone (by omega)
  have h₅ : entropy_bound_m (2 * e + 1) ≤ entropy_bound_m (2 * e + 2) := entropy_bound_m_is_monotone (by omega)
  unfold masking_structure.degree_2
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

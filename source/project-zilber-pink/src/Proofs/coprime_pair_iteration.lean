import Proofs.filtration_data_infrastructure

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace coprime_pair_iteration_bounds

theorem tower_step_preserves_membership (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_step_membership (fun v => (E.fin v).2) e e).2

theorem coprime_pair_max_natAbs_ge_one_coprime_pair_iteration_bounds {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem iterate_natAbs_le_max_pow (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (row_vector_from_pair p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [row_vector_from_pair, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem step_map_witt_coefficient (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : ℤ × ℤ} (hp : E.bounded_prime_predicate ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.atom_collection (j + 1)).map (matrix_map_int_to_ring A.F (row_vector_from_pair p (j + 1))) =
      (E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))).step ((E.is_real_vector : ℝ) - j) := by
  have hidx : E.property_R_monotone_with_params ((E.is_real_vector : ℝ) - j) = j + 1 := by
    show ((E.is_real_vector : ℤ) - ⌈(E.is_real_vector : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.is_real_vector : ℝ) - j⌉ = (E.is_real_vector : ℤ) - j := by
      rw [show (E.is_real_vector : ℝ) - j = (((E.is_real_vector : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_map_divisor_eval hp, hidx]
  exact congrArg (fun t => (E.atom_collection (j + 1)).map t) (pair_operation_commutes_with_ring_map (Int.castRingHom A.F) p (j + 1))

end coprime_pair_iteration_bounds

open coprime_pair_iteration_bounds in
theorem degree_drop_bound_for_coprime_vanishing : ∀ (_ : bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.degree_subtract_image_bound), degree_drop_bound_degree_bound_main_theorems := by
  intro h_degree_bound_47 A k E p j hcop hp hj
  have pos := coprime_pair_max_natAbs_ge_one_coprime_pair_iteration_bounds hcop
  have K := h_degree_bound_47 A (row_vector_from_pair p (j + 1)) (E.atom_collection (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (tower_step_preserves_membership A E (j + 1)) (pow_ne_zero j (by omega)) (iterate_natAbs_le_max_pow p j)
  rw [step_map_witt_coefficient A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : entropy_bound_m (j + 1 + 1) ≤ entropy_bound_m (4 * E.is_real_vector + 1) := entropy_bound_m_is_monotone (by omega)
  have h₀ := nonneg_something (4 * E.is_real_vector + 1)
  have hK : height_correction_term_height_correction_bilinear_congruence A (E.atom_collection (j + 1)) (row_vector_from_pair p (j + 1)) ≤
      finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))).step ((E.is_real_vector : ℝ) - j)) * (j * ht p) + 2 * entropy_bound_m (j + 1 + 1) := by
    unfold height_correction_term_height_correction_bilinear_congruence
    rw [ht, step_map_witt_coefficient A E hp j]
    exact K
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

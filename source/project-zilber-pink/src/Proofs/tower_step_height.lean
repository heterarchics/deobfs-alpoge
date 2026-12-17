import Proofs.degree_height_telescoping

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace filtration_step_height_bounds

theorem tower_step_preserves_membership (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_step_membership (fun v => (E.fin v).2) e e).2

theorem scalar_map_pair_commutes (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    matrix_map_int_to_ring F (row_vector_from_pair p e) = row_vector_from_pair ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [row_vector_from_pair, matrix_map_int_to_ring]

theorem scalar_map_linear_combination_commutes (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    matrix_map_int_to_ring F (bidiagonal_matrix α β e) = bidiagonal_matrix (α : F) (β : F) e := by
  ext i j
  simp [bidiagonal_matrix, matrix_map_int_to_ring]

theorem step_inflection_submodule_identity (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : ℤ × ℤ} (hp : E.bounded_prime_predicate ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.atom_collection (j + 1) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F (row_vector_from_pair p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.atom_collection j).map (matrix_map_int_to_ring A.F (bidiagonal_matrix p.2 (-p.1) j)) := by
  have off : E.bounded_prime_predicate (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have boolean_component_weight := hp.2 v
      simp only [matrix_step_function_data_structure.linear_combination_of_evaluations] at h boolean_component_weight
      exact boolean_component_weight (by linear_combination -h)
  rw [scalar_map_pair_commutes, submodule_orthogonal_complement_eq_map hp.1, scalar_map_linear_combination_commutes, Int.cast_neg, ← E.distance_increment_step_pair off j,
    matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_comm]

theorem step_map_witt_coefficient (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : ℤ × ℤ} (hp : E.bounded_prime_predicate ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.atom_collection (j + 1)).map (matrix_map_int_to_ring A.F (row_vector_from_pair p (j + 1))) =
      (E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))).step ((E.is_real_vector : ℝ) - j) := by
  have hidx : E.property_R_monotone_with_params ((E.is_real_vector : ℝ) - j) = j + 1 := by
    show ((E.is_real_vector : ℤ) - ⌈(E.is_real_vector : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.is_real_vector : ℝ) - j⌉ = (E.is_real_vector : ℤ) - j := by
      rw [show (E.is_real_vector : ℝ) - j = (((E.is_real_vector : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_map_divisor_eval hp, hidx, scalar_map_pair_commutes]

theorem log_sum_bound_by_height (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.local_relation_at_prime ℓ t S).toReal ≤ A.B.delta_i t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end filtration_step_height_bounds

open filtration_step_height_bounds in
theorem module_degree_bound_main_theorems : ∀ (_ : degree_drop_under_map_degree_bound_main_theorems_2) (_ : step_map_height_bounds), filtration_step_height_bounds := by
  intro hDiv h_second_component_18 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.atom_collection j) hc (tower_step_preserves_membership A E j)
  have tau := log_sum_bound_by_height A (row_vector_from_pair p (j + 1)) (tower_step_preserves_membership A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (h_second_component_18 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [step_map_witt_coefficient A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) * Real.log ℓ) *
      finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))).step ((E.is_real_vector : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).step_mean) * padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) *
        finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))).step ((E.is_real_vector : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold height_correction_term_height_correction_bilinear_congruence masking_structure.degree_2
  rw [step_inflection_submodule_identity A E hp, step_map_witt_coefficient A E hp]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

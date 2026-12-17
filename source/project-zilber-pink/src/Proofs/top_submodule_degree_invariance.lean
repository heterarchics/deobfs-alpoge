import Proofs.degree_submodule_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace top_submodule_degree_invariance

variable (A : masking_structure)

theorem equiv_index_product_is_one {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    equivalence_permutation_matrix A.F e * equivalence_permutation_matrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [equivalence_permutation_matrix, Ne.symm hk])
    (by simp)]
  simp [equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem top_submodule_map_eq_top {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (equivalence_permutation_matrix A.F e) = ⊤ :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_map_eq_top (equiv_index_product_is_one A e)

theorem deg_top_invariant {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← top_submodule_map_eq_top A e, A.dg.reindex e ⊤ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top ι)]

theorem degree_top_sum_unit_invariant (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.top_tensor_top_eq_top, A.dg.sum_submodule _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top ι) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degree_top_eq_zero_height_and_prime_bounds_2
  rw [unit, add_zero]

theorem degree_top_fin_eq_zero (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degree_top_sum_unit_invariant, deg_top_invariant A (Equiv.emptySum (Fin 0) Unit)]
    exact A.degree_top_eq_zero_height_and_prime_bounds_2
  | succ n ih =>
    rw [← deg_top_invariant A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      degree_top_sum_unit_invariant, ih]

theorem degree_top_eq_zero_height_and_prime_bounds_2 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [deg_top_invariant A (Fintype.equivFin ι), degree_top_fin_eq_zero]

theorem summable_log_primes_times {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.local_relation_at_prime ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem matrix_entry_natAbs_bounded {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : matrix_max_abs_entry t ≤ N) (k : κ) (j : ι ⊕ κ) : (matrix_submodule_construction.matrix_injection t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [matrix_submodule_construction.matrix_injection, Matrix.one_apply, h] using hN
    · simp [matrix_submodule_construction.matrix_injection, h]

end top_submodule_degree_invariance

open top_submodule_degree_invariance in
theorem degree_prime_sum_bound_degree_bound_main_assembly_2 (volume : degree_subtract_image_bound) (graph : degree_pullback_bound) : top_submodule_degree_invariance := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive ((⊤ : A.M.Sub ι).sum_submodule Λ) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top ι) hΛ
  have atom_2 := volume A (matrix_submodule_construction.matrix_injection t) _ N hS (by omega) (matrix_entry_natAbs_bounded hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).sum_submodule Λ) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F (matrix_submodule_construction.matrix_injection t)) ⊥ =
      matrix_submodule_construction.section_agrees_on_neighborhood (matrix_map_int_to_ring A.F t) Λ := by
    rw [matrix_submodule_construction.map_commutes_with_adjugate]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).sum_submodule Λ) = A.dg.deg Λ := by
    rw [A.dg.sum_submodule _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top ι) hΛ, degree_top_eq_zero_height_and_prime_bounds_2, zero_add]
  have rank : finite_strict_complete_distance.theta_log_map (((⊤ : A.M.Sub ι).sum_submodule Λ).map (matrix_map_int_to_ring A.F (matrix_submodule_construction.matrix_injection t))) ≤ Fintype.card κ :=
    (finite_strict_complete_distance.rank_monotone_in_naturals le_top).trans_eq (by rw [finite_strict_complete_distance.rank_top_formula, A.lift_sum_formula, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.local_relation_at_prime ℓ (matrix_submodule_construction.matrix_injection t) ((⊤ : A.M.Sub ι).sum_submodule Λ)).toReal ≤
      A.B.delta_i (matrix_submodule_construction.matrix_injection t) ((⊤ : A.M.Sub ι).sum_submodule Λ) :=
    (summable_log_primes_times A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : entropy_bound_m (Fintype.card ι + Fintype.card κ) ≤ entropy_bound_m (Fintype.card ι + 2 * Fintype.card κ) := entropy_bound_m_is_monotone (by omega)
  rw [ker, split, sizes] at atom_2
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

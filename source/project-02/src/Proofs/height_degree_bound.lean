import Proofs.degree_submodule_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k)

private theorem lam_z_in : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (matrix_submodule_construction.lam E.z E.R) := by
  rw [matrix_submodule_construction.lam, singletons_iInf, ← Finset.inf_univ_eq_iInf]
  exact matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.covered_inf _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem matrix_coefficient_bound_height_and_prime_bounds (v : Fin k) (i j : Fin 2) : |E.degree_shifted_map v i j| ≤ E.H := by
  have le : (E.degree_shifted_map v i j).natAbs ≤ matrix_max_abs_entry (E.degree_shifted_map v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.degree_shifted_map v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem height_at_least_one_height_and_prime_bounds (hR : 1 ≤ E.total_rank_sum) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.degree_shifted_map v = 0 := by
    ext i j
    simpa [h] using matrix_coefficient_bound_height_and_prime_bounds E v i j
  simpa [zero] using E.one v

private theorem power_bound_degree_bound_main_assembly (e : ℕ) : matrix_max_abs_entry (matrix_submodule_construction.co E.degree_shifted_map E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.degree_shifted_map v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using matrix_coefficient_bound_height_and_prime_bounds E v _ _
  have int : |matrix_submodule_construction.co E.degree_shifted_map E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [matrix_submodule_construction.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using matrix_submodule_construction.trunc_entry_bound adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem comap_lam_property (comap : top_submodule_degree_invariance) (lam : degree_additivity_properties) : degree_lower_bound_with_prime_correction := by
  intro A k E e s hR he
  have hH := height_at_least_one_height_and_prime_bounds E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (matrix_submodule_construction.co E.degree_shifted_map E.R e) (matrix_submodule_construction.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (lam_z_in E) hN (power_bound_degree_bound_main_assembly E e)
  rw [lam A E, ← matrix_submodule_construction.decomposition_eval_eq_infimum E.tomatrix_step_function_data_structure E.cast E.one e, Fintype.card_fin, matrix_submodule_construction.sigma_type_card,
    ← matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum] at law
  have mapped_sub := A.dg.nonpos _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map (matrix_map_int_to_ring A.F (matrix_submodule_construction.encoding_to (matrix_submodule_construction.co E.degree_shifted_map E.R e)))
    (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top _) (lam_z_in E)))
  have analytic_continuation_bound_instance := matrix_submodule_construction.two_r_times_five_phi_bound (e := e) (R := E.total_rank_sum) (H := E.H) (m := E.total_rank_sum) (by omega) le_rfl hR hH
  rw [matrix_submodule_construction.error_term_def, Real.log_pow] at analytic_continuation_bound_instance
  push_cast at law analytic_continuation_bound_instance
  rw [Real.log_pow] at law
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

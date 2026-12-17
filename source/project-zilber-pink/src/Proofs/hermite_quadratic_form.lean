module
public import Proofs.projective_line_submodule
public import Proofs.submodule_rank_entropy
public import Proofs.matrix_polynomial_degree_bounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {n : ℕ}

def cons_vector (H : Matrix (Fin 3) (Fin 3) K) : poly3 K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem is_linear_map (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : cons_vector H (linear_combination_of_evaluations l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [cons_vector, linear_combination_of_evaluations, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem coeff_degree_product_bound {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) (d : ℕ) : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx => natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem hermite_coeff_degree_bound (H : Matrix (Fin 3) (Fin 3) K) (F : poly3 K) (d : ℕ) :
    ((cons_vector H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [cons_vector, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine coeff_degree_product_bound hp (fun e => ?_) d
    rcases e with _ | _ | e <;> simp [cons_vector]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

abbrev local_chart_data_theta_series_lie_algebra (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def quadratic_form_coefficient_matrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → poly3 K) : Matrix (local_chart_data_theta_series_lie_algebra q) ι K := fun a j =>
  ((cons_vector H (f j)).coeff a.1).coeff a.2
def quadratic_form_monomial_coefficient_matrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (local_chart_data_theta_series_lie_algebra q) (spanning_communicator_condition n) K := quadratic_form_coefficient_matrix H q fun m => monomial_two_var K m.1

theorem homogeneous_component_identity {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → poly3 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : quadratic_form_monomial_coefficient_matrix H q n * coeff_matrix_projective_line_submodule_rank f n = quadratic_form_coefficient_matrix H q f := by
  ext a j
  conv_rhs => rw [quadratic_form_coefficient_matrix, homogeneous_decomposition_projective_line_submodule_rank (hf j)]
  simp only [Matrix.mul_apply, quadratic_form_monomial_coefficient_matrix, quadratic_form_coefficient_matrix, coeff_matrix_projective_line_submodule_rank, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def adjusted_value (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (local_chart_data_theta_series_lie_algebra q) :=
  cocycle_rotation_degree_bounds.indexed_comap_iInf (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : local_chart_data_theta_series_lie_algebra q)) fun d => A (d + 1)

theorem multiset_membership_iff_slices {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (adjusted_value q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  cocycle_rotation_degree_bounds.mem_lift_iff_forall_comp _

theorem sum_decomposition_projective_line_submodule_rank (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    sub_mod_rank (adjusted_value q A) = ∑ d ∈ Finset.range q, sub_mod_rank (A (d + 1)) := by
  rw [adjusted_value, rank_of_bijective_dependent_sum (f := fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : local_chart_data_theta_series_lie_algebra q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d => sub_mod_rank (A (d + 1))) q

theorem inf_commutes {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, adjusted_value q (A v) = adjusted_value q fun e => ⨅ v, A v e := by
  simp only [adjusted_value, cocycle_rotation_degree_bounds.indexed_comap_iInf, finite_strict_complete_distance.comap_inf_commutes]; exact iInf_comm

theorem coeff_factorization_via_matrix {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : poly3 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (cons_vector H (linear_combination_of_evaluations l ^ j * F)).coeff d = matrix_row_to_poly g 0 ^ j * f := by
  have h_linear_map : cons_vector H (linear_combination_of_evaluations l) = X * C (C c * matrix_row_to_poly g 0) := by
    rw [is_linear_map, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, h_linear_map, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with h_j_def
  · refine ⟨C (c ^ j) * (cons_vector H F).coeff (d - j), growth_bound_structure.natDegree_lt_imp_degree_lt ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := hermite_coeff_degree_bound H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

theorem mapped_bound_via {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (sub_matrix_from_step g z R n).map (quadratic_form_monomial_coefficient_matrix H q n) ≤ adjusted_value q (growth_bound_structure.sigma_w_bound g' fun j => z.step (R - j)) := by
  rw [sub_matrix_from_step, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, reindex_projective_line_submodule_rank, homogeneous_component_identity H q fun m => is_homogeneous_projective_line_submodule_rank g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (pi_mem_iff_forall _ x).1 hx
  have hsum : multiplicative_action_instance M.W (quadratic_form_coefficient_matrix H q fun m : spanning_communicator_condition n => product_of_linear_forms_projective_line_submodule_rank g m.1) x =
      ∑ m, fun a => quadratic_form_coefficient_matrix H q (fun m : spanning_communicator_condition n => product_of_linear_forms_projective_line_submodule_rank g m.1) a m • x m := by
    funext a; rw [mulVec_apply_x, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => multiset_membership_iff_slices.2 fun d => ?_
  obtain ⟨f, hf, hcoeff⟩ := coeff_factorization_via_matrix hl (m.1 0) (linear_combination_of_evaluations (g 1) ^ m.1 1 * linear_combination_of_evaluations (g 2) ^ m.1 2) d
  have boolean_component_weight : (fun i : Fin (d + 1) => quadratic_form_coefficient_matrix H q (fun m : spanning_communicator_condition n => product_of_linear_forms_projective_line_submodule_rank g m.1) ⟨d, i⟩ m • x m) =
      growth_bound_structure.fin_enum_to_poly_ring ((d : ℕ) + 1) (matrix_row_to_poly g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [quadratic_form_coefficient_matrix, growth_bound_structure.fin_enum_to_poly_ring, product_of_linear_forms_projective_line_submodule_rank, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [boolean_component_weight]
  refine growth_bound_structure.shifted_eval_in_submodule hg' _ (fun r hr => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds

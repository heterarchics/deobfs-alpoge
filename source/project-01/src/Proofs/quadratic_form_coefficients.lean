module

public import Proofs.projective_line_coeff_matrix
public import Proofs.submodule_rank_inequality
public import Proofs.poly_degree_bounds_2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {n : ℕ}

def cons_derivations (H : Matrix (Fin 3) (Fin 3) K) : poly3 K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem quadratic_form_map_evaluation (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : cons_derivations H (linear_map_preserves_reduction l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [cons_derivations, linear_map_preserves_reduction, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem quadratic_form_coeff_degree_bound (H : Matrix (Fin 3) (Fin 3) K) (F : poly3 K) (d : ℕ) :
    ((cons_derivations H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [cons_derivations, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, cons_derivations, MvPolynomial.aeval_X, ← cons_derivations, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev local_chart_data_theta_series_lie_algebra (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def quadratic_form_coefficient_matrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → poly3 K) : Matrix (local_chart_data_theta_series_lie_algebra q) ι K := fun a j =>
  ((cons_derivations H (f j)).coeff a.1).coeff a.2
def quadratic_form_monomial_coefficient_matrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (local_chart_data_theta_series_lie_algebra q) (spanning_communicator_condition n) K := quadratic_form_coefficient_matrix H q fun m => product_powers K m.1

theorem homogeneous_coeff_identity {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → poly3 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : quadratic_form_monomial_coefficient_matrix H q n * coeff_matrix_projective_line_submodule_rank f n = quadratic_form_coefficient_matrix H q f := by
  ext a j
  exact linear_map_eval_on_homogeneous_poly (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (cons_derivations H).toLinearMap) (hf j)

def adjusted_value (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (local_chart_data_theta_series_lie_algebra q) :=
  cocycle_rotation_degree_bounds.indexed_comap_iInf (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : local_chart_data_theta_series_lie_algebra q)) fun d => A (d + 1)

theorem submodule_pi_membership {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (adjusted_value q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := cocycle_rotation_degree_bounds.mem_indexed_comap_iInf_iff _

theorem submodule_pi_dim (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    sub_mod_rank (adjusted_value q A) = ∑ d ∈ Finset.range q, sub_mod_rank (A (d + 1)) := by
  rw [adjusted_value, sub_mod_rank_bijective_sum Function.bijective_id, Finset.sum_range fun d => sub_mod_rank (A (d + 1))]

theorem submodule_pi_inf_commute {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, adjusted_value q (A v) = adjusted_value q fun e => ⨅ v, A v e :=
  sub_ext_iff_mem fun _ => by simp only [cocycle_rotation_degree_bounds.mem_iInf_iff_forall_mem, submodule_pi_membership]; exact forall_comm

theorem coeff_factorization_under_vecmul {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : poly3 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (cons_derivations H (linear_map_preserves_reduction l ^ j * F)).coeff d = matrix_row_to_poly g 0 ^ j * f := by
  have e : cons_derivations H (linear_map_preserves_reduction l) = C (matrix_row_to_poly g 0) * C (C c) * X := by
    simp only [quadratic_form_map_evaluation, hl, matrix_row_to_poly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (quadratic_form_coeff_degree_bound H F (d - j))
    exact pair_valuation_existence.natDegree_lt_imp_degree_lt (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem mapped_inequality_submodule_bound {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (sub_matrix_from_step g z R n).map (quadratic_form_monomial_coefficient_matrix H q n) ≤ adjusted_value q (pair_valuation_existence.bool_injection g' fun j => z.step (R - j)) := by
  rw [sub_matrix_from_step, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, coeff_matrix_eq_coeff_matrix_of_products, homogeneous_coeff_identity H q (matrix_substituted_monomial_is_homogeneous g)]
  rintro _ ⟨x, hx, rfl⟩
  refine submodule_pi_membership.2 fun d => ?_
  have e : (fun i => H_det_one M.W (quadratic_form_coefficient_matrix H q fun m : spanning_communicator_condition n => product_of_linear_forms_projective_line_submodule_rank g m.1) x ⟨d, i⟩) =
      ∑ m : spanning_communicator_condition n, pair_valuation_existence.to_int_finsupp (d + 1) ((cons_derivations H (product_of_linear_forms_projective_line_submodule_rank g m.1)).coeff d) (x m) := by
    funext i
    rw [mulVec_apply_x, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := coeff_factorization_under_vecmul hl (m.1 0) (linear_map_preserves_reduction (g 1) ^ m.1 1 * linear_map_preserves_reduction (g 2) ^ m.1 2) d
  rw [product_of_linear_forms_projective_line_submodule_rank, Fin.prod_univ_three, mul_assoc, e]
  refine pair_valuation_existence.polynomial_shift_in_block_submodule hg' _ (fun r hr => z.anti ?_ ((pi_sub_mem_iff _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds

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

def truncation_submodule (H : Matrix (Fin 3) (Fin 3) K) : poly3 K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem hermite_polynomial_expansion (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : truncation_submodule H (integral_step_def l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [truncation_submodule, integral_step_def, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem coeff_degree_product_bound {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) (d : ℕ) : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx => natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem hermite_coeff_degree_bound (H : Matrix (Fin 3) (Fin 3) K) (F : poly3 K) (d : ℕ) :
    ((truncation_submodule H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [truncation_submodule, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine coeff_degree_product_bound hp (fun e => ?_) d
    rcases e with _ | _ | e <;> simp [truncation_submodule]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

abbrev triangular_index_type (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def quadratic_form_coefficient_matrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → poly3 K) : Matrix (triangular_index_type q) ι K := fun a j =>
  ((truncation_submodule H (f j)).coeff a.1).coeff a.2
def quadratic_form_monomial_coefficient_matrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (triangular_index_type q) (fin3_antidiag_type n) K := quadratic_form_coefficient_matrix H q fun m => height_submatrix_bound K m.1

theorem homogeneous_component_identity {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → poly3 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : quadratic_form_monomial_coefficient_matrix H q n * coeff_matrix_projective_line_submodule_rank f n = quadratic_form_coefficient_matrix H q f := by
  ext a j
  conv_rhs => rw [quadratic_form_coefficient_matrix, homogeneous_decomposition_projective_line_submodule_rank (hf j)]
  simp only [Matrix.mul_apply, quadratic_form_monomial_coefficient_matrix, quadratic_form_coefficient_matrix, coeff_matrix_projective_line_submodule_rank, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def submodule_pi_construction (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (triangular_index_type q) :=
  cocycle_rotation_degree_bounds.indexed_comap_iInf (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : triangular_index_type q)) fun d => A (d + 1)

theorem multiset_membership_iff_slices {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (submodule_pi_construction q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  cocycle_rotation_degree_bounds.mem_lift_iff_forall_comp _

theorem sum_decomposition_projective_line_submodule_rank (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    sub_mod_rank (submodule_pi_construction q A) = ∑ d ∈ Finset.range q, sub_mod_rank (A (d + 1)) := by
  rw [submodule_pi_construction, rank_of_bijective_dependent_sum (f := fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : triangular_index_type q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d => sub_mod_rank (A (d + 1))) q

theorem inf_commutes {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, submodule_pi_construction q (A v) = submodule_pi_construction q fun e => ⨅ v, A v e := by
  simp only [submodule_pi_construction, cocycle_rotation_degree_bounds.indexed_comap_iInf, finite_strict_complete_distance.comap_inf_commutes]; exact iInf_comm

theorem coeff_factorization_via_matrix {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : poly3 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (truncation_submodule H (integral_step_def l ^ j * F)).coeff d = matrix_row_to_poly g 0 ^ j * f := by
  have h_linear_map_2 : truncation_submodule H (integral_step_def l) = X * C (C c * matrix_row_to_poly g 0) := by
    rw [hermite_polynomial_expansion, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, h_linear_map_2, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with h_j_def
  · refine ⟨C (c ^ j) * (truncation_submodule H F).coeff (d - j), pair_valuation_existence.natDegree_lt_imp_degree_lt ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := hermite_coeff_degree_bound H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

theorem mapped_bound_via {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (sub_matrix_from_step g z R n).map (quadratic_form_monomial_coefficient_matrix H q n) ≤ submodule_pi_construction q (pair_valuation_existence.bool_injection g' fun j => z.step (R - j)) := by
  rw [sub_matrix_from_step, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, reindex_projective_line_submodule_rank, homogeneous_component_identity H q fun m => is_homogeneous_projective_line_submodule_rank g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (pi_mem_iff_forall _ x).1 hx
  have hsum : base_tag_true M.W (quadratic_form_coefficient_matrix H q fun m : fin3_antidiag_type n => product_of_linear_forms_projective_line_submodule_rank g m.1) x =
      ∑ m, fun a => quadratic_form_coefficient_matrix H q (fun m : fin3_antidiag_type n => product_of_linear_forms_projective_line_submodule_rank g m.1) a m • x m := by
    funext a; rw [mulVec_apply_x, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => multiset_membership_iff_slices.2 fun d => ?_
  obtain ⟨f, hf, hcoeff⟩ := coeff_factorization_via_matrix hl (m.1 0) (integral_step_def (g 1) ^ m.1 1 * integral_step_def (g 2) ^ m.1 2) d
  have boolean_component_weight : (fun i : Fin (d + 1) => quadratic_form_coefficient_matrix H q (fun m : fin3_antidiag_type n => product_of_linear_forms_projective_line_submodule_rank g m.1) ⟨d, i⟩ m • x m) =
      pair_valuation_existence.one_point_coords ((d : ℕ) + 1) (matrix_row_to_poly g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [quadratic_form_coefficient_matrix, pair_valuation_existence.one_point_coords, product_of_linear_forms_projective_line_submodule_rank, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [boolean_component_weight]
  refine pair_valuation_existence.shifted_eval_in_submodule hg' _ (fun r hr => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds

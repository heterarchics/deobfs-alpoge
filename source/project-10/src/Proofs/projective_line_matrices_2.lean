module

public import Proofs.matrix_inverse_polynomials
public import Proofs.projective_line_submodule_rank

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev main_theorems_and_valuation_conditions : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev valuation_data_diophantine_approximation_framework_2 : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def param_to_point : valuation_data_diophantine_approximation_framework_2 p → OnePoint (ZMod p) → main_theorems_and_valuation_conditions p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem param_to_point_injective (x : valuation_data_diophantine_approximation_framework_2 p) : Function.Injective (param_to_point x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [param_to_point]

theorem double_sum_over_params (f : main_theorems_and_valuation_conditions p → ℝ) : ∑ x, ∑ t, f (param_to_point x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, param_to_point, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def line_matrix (l : main_theorems_and_valuation_conditions p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => jordan_block_3x3 p x.1 x.2

theorem line_matrix_nonsingular (l : main_theorems_and_valuation_conditions p) : (line_matrix K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [line_matrix]
  · induction j using OnePoint.rec <;> simp [line_matrix, jordan_block_3x3, Matrix.det_fin_three]

variable (K) in
def param_matrix : valuation_data_diophantine_approximation_framework_2 p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem param_matrix_nonsingular (x : valuation_data_diophantine_approximation_framework_2 p) : (param_matrix K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [param_matrix, Matrix.det_fin_three]
  · simp [param_matrix, Matrix.det_fin_three]

theorem vecmul_param_line_relation (x : valuation_data_diophantine_approximation_framework_2 p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (line_matrix K (param_to_point x t) 0) (param_matrix K x) =
    ![c * one_point_to_matrix_matrix_step_filtration_foundations (onepoint_embedding_zmodp_to_k p t) 0 0, c * one_point_to_matrix_matrix_step_filtration_foundations (onepoint_embedding_zmodp_to_k p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [line_matrix, param_to_point, param_matrix, onepoint_embedding_zmodp_to_k, one_point_to_matrix_matrix_step_filtration_foundations, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [line_matrix, jordan_block_3x3, param_to_point, param_matrix, onepoint_embedding_zmodp_to_k, one_point_to_matrix_matrix_step_filtration_foundations, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [line_matrix, jordan_block_3x3, param_to_point, param_matrix, onepoint_embedding_zmodp_to_k, one_point_to_matrix_matrix_step_filtration_foundations, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [line_matrix, jordan_block_3x3, param_to_point, param_matrix, onepoint_embedding_zmodp_to_k, one_point_to_matrix_matrix_step_filtration_foundations, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem distinct_rows_annihilator {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2 * H' j 2 - H j 2 * H' i 2)⁻¹ • (H' j 2 • Pi.single i 1 - H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring

theorem distinct_params_annihilator (x y : valuation_data_diophantine_approximation_framework_2 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (param_matrix K x) 2 = 1 ∧ Matrix.vecMul l (param_matrix K y) 2 = 0 := by
  refine distinct_rows_annihilator ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj : ∀ a b : ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [param_matrix]
  · induction j using OnePoint.rec <;> simp [param_matrix] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [param_matrix] at h₁ h₂
  · simp_all [param_matrix, Prod.ext_iff]

theorem quadratic_integral_bound [Infinite K] {z : main_theorems_and_valuation_conditions p → M.F} {R : ℕ} (hz : ∀ l, is_step_function_matrix_step_filtration_foundations (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.top_val - (n + 1) * ∑ l, linear_function_of_x (z l) R - p * ∑ l, quadratic_expression_probabilistic_independence_bounds (z l) R +
      ∑ x, quadratic_expression_probabilistic_independence_bounds (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p fun t => z (param_to_point x t)) R OnePoint.infty) ((p + 1) * R) ≤
    log_cubed_bound (⨅ l, sub_matrix_from_step (line_matrix K l) (z l) R n : M.Sub (grid_index_type n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (valuation_data_diophantine_approximation_framework_2 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := matrix_inverse_existence_from_polynomials (param_matrix_nonsingular (K := K)) distinct_params_annihilator q hn
  have key := sub_mod_rank_main_ineq (fun l => sub_matrix_from_step (line_matrix K l) (z l) R n) param_to_point param_to_point_injective
    (fun x => quadratic_form_monomial_coefficient_matrix (param_matrix K x) q n) S hS (fun x t => submodule_from_matrix_and_step_function (one_point_to_matrix_matrix_step_filtration_foundations (onepoint_embedding_zmodp_to_k p t)) (z (param_to_point x t)) R q)
    fun x t => mapped_inequality_submodule_bound (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero) (vecmul_param_line_relation x t).choose_spec _ R q n
  have line : ∀ l, sub_mod_rank (sub_matrix_from_step (line_matrix K l) (z l) R n) = (n + 1) * linear_function_of_x (z l) R - quadratic_expression_probabilistic_independence_bounds (z l) R := fun l =>
    det_subspace_dim_bound (line_matrix_nonsingular l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => projective_line_sum_minus_infimum_identity (fun t => hz (param_to_point x t)) le_rfl, Finset.sum_sub_distrib,
    double_sum_over_params fun l => quadratic_expression_probabilistic_independence_bounds (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sub_mod_rank, val_top_formula, card_degree_n_monomials] at key
  linarith

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds

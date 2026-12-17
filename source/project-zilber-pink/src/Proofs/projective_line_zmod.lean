module
public import Proofs.homogeneous_poly_separation
public import Proofs.sub_mod_rank_transform

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev main_theorems_and_valuation_conditions : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev valuation_data_diophantine_approximation_framework_2 : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def param_to_point : valuation_data_diophantine_approximation_framework_2 p → OnePoint (ZMod p) → main_theorems_and_valuation_conditions p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem projective_line_embedding_injective (x : valuation_data_diophantine_approximation_framework_2 p) : Function.Injective (param_to_point x) := by
  intro t t' h
  rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [param_to_point]

private theorem one_point_sum_split {β : Type} [AddCommMonoid β] (g : OnePoint (ZMod p) → β) :
    ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a := Fintype.sum_option g

theorem double_sum_reindexing_projective_line_submodule_rank_3 (f : main_theorems_and_valuation_conditions p → ℝ) : ∑ x, ∑ t, f (param_to_point x t) = (p + 1) * ∑ l, f l := by
  have shift : ∀ s b : ZMod p, ∑ a : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := fun s b =>
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have off : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      p * ∑ s : ZMod p, ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    simp only [shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one_point_sum_split, param_to_point,
    OnePoint.elim_infty, OnePoint.elim_some]
  simp only [Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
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

theorem matrix_det_nonzero_projective_line_submodule_rank (x : valuation_data_diophantine_approximation_framework_2 p) : (param_matrix K x).det ≠ 0 := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [param_matrix, Matrix.det_fin_three]

theorem vecMul_proportional_to_basis (x : valuation_data_diophantine_approximation_framework_2 p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (line_matrix K (param_to_point x t) 0) (param_matrix K x) =
    ![c * one_point_matrix_matrix_step_filtration_foundations (proportional_entries_from p t) 0 0, c * one_point_matrix_matrix_step_filtration_foundations (proportional_entries_from p t) 0 1, 0] := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec <;> induction t using OnePoint.rec;
      induction t using OnePoint.rec] <;>
    first
    | (refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [param_to_point, line_matrix, jordan_block_3x3, param_matrix, one_point_matrix_matrix_step_filtration_foundations, proportional_entries_from, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [param_to_point, line_matrix, jordan_block_3x3, param_matrix, one_point_matrix_matrix_step_filtration_foundations, proportional_entries_from, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three])

theorem exists_row_orthogonal_to_third_col {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, hij⟩ := h
  set D := H i 2 * H' j 2 - H j 2 * H' i 2
  have hD : D ≠ 0 := sub_ne_zero.2 hij
  have ev : ∀ G : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMul (fun k => ((if k = i then H' j 2 else 0) - (if k = j then H' i 2 else 0)) / D) G 2 =
        (G i 2 * H' j 2 - G j 2 * H' i 2) / D := fun G => by
    simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨_, (ev H).trans (div_self hD), (ev H').trans ?_⟩
  rw [mul_comm (H' i 2), sub_self, zero_div]

theorem distinct_points_separable_by_row (x y : valuation_data_diophantine_approximation_framework_2 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (param_matrix K x) 2 = 1 ∧ Matrix.vecMul l (param_matrix K y) 2 = 0 := by
  apply exists_row_orthogonal_to_third_col
  have inj := (algebraMap (ZMod p) K).injective
  rcases x with j | ⟨a, b⟩ <;> rcases y with j' | ⟨a', b'⟩
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec
    · exact absurd rfl h
    iterate 2 exact ⟨1, 2, by simp [param_matrix]⟩
    rename_i s' s
    have hs : s ≠ s' := fun e => h (by rw [e])
    exact ⟨1, 2, by simp [param_matrix, inj.eq_iff, hs.symm]⟩
  · induction j using OnePoint.rec
    exacts [⟨0, 1, by simp [param_matrix]⟩, ⟨0, 2, by simp [param_matrix]⟩]
  · induction j' using OnePoint.rec
    exacts [⟨0, 1, by simp [param_matrix]⟩, ⟨0, 2, by simp [param_matrix]⟩]
  · by_cases ha : a = a'
    · subst ha
      have hb : b ≠ b' := fun e => h (by rw [e])
      exact ⟨0, 2, by simp [param_matrix, inj.eq_iff, hb.symm]⟩
    · exact ⟨0, 1, by simp [param_matrix, inj.eq_iff, Ne.symm ha]⟩

theorem indicator_energy_bound [Infinite K] {z : main_theorems_and_valuation_conditions p → M.F} {R : ℕ} (hz : ∀ l, is_step_function_matrix_step_filtration_foundations (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.lift_sum_formula - (n + 1) * ∑ l, linear_function_of_x (z l) R - p * ∑ l, product_sum_exchange (z l) R +
      ∑ x, product_sum_exchange (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p fun t => z (param_to_point x t)) R OnePoint.infty) ((p + 1) * R) ≤
    theta_log_map (⨅ l, sub_matrix_from_step (line_matrix K l) (z l) R n : M.Sub (spanning_communicator_condition n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (valuation_data_diophantine_approximation_framework_2 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn2
  obtain ⟨S, hS⟩ := matrix_split_idempotent (H := param_matrix K) (fun x => matrix_det_nonzero_projective_line_submodule_rank x) (fun x y h => distinct_points_separable_by_row x y h) q hn
  have loc := entropy_sum_le_global_entropy (M := M) (fun l => sub_matrix_from_step (line_matrix K l) (z l) R n) param_to_point projective_line_embedding_injective
    (fun x => quadratic_form_monomial_coefficient_matrix (param_matrix K x) q n) S hS (fun x t => submodule_from_matrix_and_step_function (one_point_matrix_matrix_step_filtration_foundations (proportional_entries_from p t)) (z (param_to_point x t)) R q)
    fun x t => by
      obtain ⟨c, hc⟩ := vecMul_proportional_to_basis (K := K) x t
      exact mapped_bound_via (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero) hc _ R q n
  rw [Finset.sum_congr rfl fun x _ => sum_minus_infimum_identity_bounded_step_functions (fun t => hz (param_to_point x t)) le_rfl,
    Finset.sum_sub_distrib, double_sum_reindexing_projective_line_submodule_rank_3 fun l => product_sum_exchange (z l) R] at loc
  have col : ∀ l, sub_mod_rank (sub_matrix_from_step (line_matrix K l) (z l) R n) = (n + 1) * linear_function_of_x (z l) R - product_sum_exchange (z l) R :=
    fun l => det_nonzero_subspace_dim_identity (line_matrix_nonsingular l) (hz l) (by omega)
  simp only [col, Finset.sum_sub_distrib, ← Finset.mul_sum] at loc
  unfold sub_mod_rank at loc
  rw [rank_top_formula, card_pi_antidiag] at loc
  linarith

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds

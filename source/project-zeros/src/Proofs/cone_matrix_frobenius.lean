module
public import Proofs.cone_relation_decomposition
public import Proofs.modular_form_convolution
public import Proofs.spectral_lift_constructions
public import Proofs.uniform_random_var_equiv

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime]

def cone_matrix_rep (n : ℕ) : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, (s.val : ZMod (p ^ n)); 0, 1]

theorem cone_matrix_is_unit (n : ℕ) (v : OnePoint (ZMod p)) : IsUnit (cone_matrix_rep n v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases v with
  | infty => simp [cone_matrix_rep, Matrix.det_fin_two_of]
  | coe s => simp [cone_matrix_rep, Matrix.det_fin_two_of]

theorem cone_matrix_action_on_zero {n : ℕ} (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    integral_step_def (cone_matrix_rep n v 0) ![E₁, E₂] = one_point_linear_combo E₁ E₂ v := by
  rw [digit_extraction_teichmuller_units.linear_combination_expand]
  cases v with
  | infty => funext ω; simp [cone_matrix_rep, one_point_linear_combo]
  | coe s => funext ω; simp [cone_matrix_rep, one_point_linear_combo]

theorem cone_matrix_action_on_one {n : ℕ} (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    integral_step_def (cone_matrix_rep n v 1) ![E₁, E₂] = one_point_swap_combo E₁ E₂ v := by
  rw [digit_extraction_teichmuller_units.linear_combination_expand]
  cases v with
  | infty => funext ω; simp [cone_matrix_rep, one_point_swap_combo]
  | coe s => funext ω; simp [cone_matrix_rep, one_point_swap_combo]

theorem zero_at_one {n : ℕ} (hn : 1 ≤ n) : tensor_decomposition_constrained p 0 (1 : ZMod (p ^ n)) = 1 := by
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  simp [tensor_decomposition_constrained, ZMod.val_one]

theorem zero_at_val {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : tensor_decomposition_constrained p 0 ((s.val : ℕ) : ZMod (p ^ n)) = s := by
  have hlt : s.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt s) (Nat.le_self_pow (by omega) p)
  unfold tensor_decomposition_constrained
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem frobenius_zero_at_zero {n : ℕ} : tensor_decomposition_constrained p 0 (0 : ZMod (p ^ n)) = 0 := by
  simp [tensor_decomposition_constrained]

theorem frobenius_cast_identity {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : tensor_decomposition_constrained p 0 (s.cast : ZMod (p ^ n)) = s := by
  rw [← ZMod.natCast_val]
  exact zero_at_val hn s

theorem frobenius_commutes_with_op_zero {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    mod_p_linear_combination i (cone_matrix_rep n v 0) ![E₁, E₂] = one_point_linear_combo (tensor_decomposition_constrained p i ∘ E₁) (tensor_decomposition_constrained p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [mod_p_linear_combination, integral_step_def, cone_matrix_rep, one_point_linear_combo, Fin.sum_univ_two, zero_at_one hn, frobenius_cast_identity hn, frobenius_zero_at_zero]
  | coe s => simp [mod_p_linear_combination, integral_step_def, cone_matrix_rep, one_point_linear_combo, Fin.sum_univ_two, zero_at_one hn, frobenius_cast_identity hn, frobenius_zero_at_zero]

theorem frobenius_commutes_with_op_one {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    mod_p_linear_combination i (cone_matrix_rep n v 1) ![E₁, E₂] = one_point_swap_combo (tensor_decomposition_constrained p i ∘ E₁) (tensor_decomposition_constrained p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [mod_p_linear_combination, integral_step_def, cone_matrix_rep, one_point_swap_combo, Fin.sum_univ_two, zero_at_one hn, frobenius_cast_identity hn, frobenius_zero_at_zero]
  | coe s => simp [mod_p_linear_combination, integral_step_def, cone_matrix_rep, one_point_swap_combo, Fin.sum_univ_two, zero_at_one hn, frobenius_cast_identity hn, frobenius_zero_at_zero]

end additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve

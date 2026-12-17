import Proofs.weighted_solution_construction

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable [size_parameter_class]

theorem sz_and_log_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : sufficient_conditions ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ size_parameter_class.sz k ∧ 2 / (size_parameter_class.sz k : ℝ) ≤ tower_double_exp_bound.inv_twelve_k_sq k / k ∧ tower_double_exp_bound.inv_twelve_k_sq k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((tower_double_exp_bound.bound_d_n_M (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ tower_double_exp_bound.inv_twelve_k_sq k / k * size_parameter_class.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k_at_least_three : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : tower_double_exp_bound.inv_twelve_k_sq k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold tower_double_exp_bound.inv_twelve_k_sq; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_sq_le_pow4 : 24 * (k:ℝ) ^ 3 ≤ size_parameter_class.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ size_parameter_class.sz k by have := size_parameter_class.lam_ge_100 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith










end multivariate_polynomial_homogeneous.combinatorial_weight_encoding

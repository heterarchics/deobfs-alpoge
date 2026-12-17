import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth

theorem tenth_root_bound_main_implication_chain_2 {x J : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ J) : x ≤ J ^ (1 / 10 : ℝ) := by
  calc x = (x ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = J ^ (1 / 10 : ℝ) := by norm_num

theorem condition_j_equivalence_main_implication_chain_2 : condition_j_as_parameter_bounds := by
  intro _ A d n S b C J t Q h
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast h.q_lower_bound
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
  have nilpotent_intertw : (4000 : ℝ) ≤ t := by linarith [h.t_lower_bound, hsq, h2]
  have flat_subproperty_from_valuation_separation : (1 : ℝ) ≤ t := by linarith
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.sigma_tendsto_at_top.b_lower_bound
  have one_le_pow_2 : (1 : ℝ) ≤ t ^ b := one_le_pow₀ flat_subproperty_from_valuation_separation
  have l_ne_one : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have path_extension_with_constraints : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    linarith
  have hp : (t ^ (b + 30)) ^ 10 ≤ J := by
    rw [← pow_mul, Nat.mul_comm]; exact h.sigma_tendsto_at_top.growth_bound_ineq
  have hx : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := tenth_root_bound_main_implication_chain_2 (by positivity) hp
  have left_kernel_of_one_minus_eps : (0 : ℝ) < J := by linarith [h.sigma_tendsto_at_top.U36_one_plus_U_bound]
  refine ⟨nilpotent_intertw, (pow_le_pow_right₀ flat_subproperty_from_valuation_separation hb).trans l_ne_one, ?_, hx, ?_⟩
  · have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right path_extension_with_constraints (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  · have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log left_kernel_of_one_minus_eps).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.sigma_tendsto_at_top.log2_le_level
    rw [Real.exp_neg]
    exact inv_anti₀ left_kernel_of_one_minus_eps hle

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth

import Proofs.sieve_approximation_implications
import Proofs.orthogonal_pair_projection
import Proofs.degree_truncation_shift
import Proofs.entropy_step_convolution

namespace bounded_height_framework_2.E.homogeneous_eval_membership_relation.approximation_transfer_3.bilinear_bound_for_negated
open entropy_decomposition_determinant bounded_height_framework_2.E bounded_height_framework_2.E.homogeneous_eval_membership_relation normed_smul_metric_space

theorem implies_bilinear_bound_main_implication : axioms_hypotheses_imply_negated_bilinear_bound := by
  intro _ _ h_mem_ideal_3 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' hl_eq_weight_inv h_cardinality hF hcard
  have h2 := (h_mem_ideal_3 S Z a b y y' e e' p m m' m'' hy hy' hl_eq_weight_inv h_cardinality hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have h_m_ne_zero : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have h_sieve_inequality : 0 ≤ S.sieve_constant := by
    have hD : 0 ≤ S.data_structure_height_bounds_and_theta_series_approximation := (d.depth_nonnegative hl_eq_weight_inv.1).trans hl_eq_weight_inv.2.2
    unfold chain_threshold_structure.sieve_constant
    exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.h_eta_pos_3.le
  have integrality_result_2 := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have eval_result := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have H_product_rule : |y.step_mean * y'.step_mean| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul integrality_result_2 eval_result (abs_nonneg _) ((abs_nonneg _).trans integrality_result_2)
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction (show entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp H_product_rule
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end bounded_height_framework_2.E.homogeneous_eval_membership_relation.approximation_transfer_3.bilinear_bound_for_negated

module
public import Proofs.admissible_valuation_limit

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem up_composition_additive_frobenius_operator_energy_estimate (a b : ℕ) (s : OnePoint K) :
    (chain_threshold_structure.up_one_order_equiv K p).up (a + b) s = (chain_threshold_structure.up_one_order_equiv K p).up a ((chain_threshold_structure.up_one_order_equiv K p).up b s) := by
  unfold chain_threshold_structure.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem scale_zero_id (s : OnePoint K) : (chain_threshold_structure.up_one_order_equiv K p).up 0 s = s := by
  simp [chain_threshold_structure.up]

theorem q_of_constructed_operator : (chain_threshold_structure.up_one_order_equiv K p).q = p := by
  rfl

variable (j : ℕ)

theorem iterate_norm_scaling_ennreal (ξ : linear_recurrence_and_polynomial_bounds p M) :
    ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ).residual_half_max = ((chain_threshold_structure.up_one_order_equiv K p).q : ENNReal) ^ j * ξ.residual_half_max := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (martingale_type_via_monotone_linear_growth.scaling_triple_identity ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

theorem iterate_preserves_property_frobenius_operator_energy_estimate {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) : ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ).martingale_integrable := by
  simp only [martingale_type_via_monotone_linear_growth.martingale_integrable] at hξ ⊢
  rw [iterate_norm_scaling_ennreal]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ

theorem pull_scales_by_q {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) : ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ).sup_value = ((chain_threshold_structure.up_one_order_equiv K p).q : ℝ) ^ j * ξ.sup_value := by
  simp only [martingale_type_via_monotone_linear_growth.sup_value]
  rw [iterate_norm_scaling_ennreal, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem pull_map_point (ξ : linear_recurrence_and_polynomial_bounds p M) (s : OnePoint K) : ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ).support_pair s = ξ.support_pair ((chain_threshold_structure.up_one_order_equiv K p).up j s) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, martingale_type_via_monotone_linear_growth.dual_scaling_identity, ← up_composition_additive_frobenius_operator_energy_estimate, show 1 + j = j + 1 from add_comm 1 j]

theorem iterate_frobenius_inner_product (ξ : linear_recurrence_and_polynomial_bounds p M) (s : OnePoint K) (z : M.F) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s ((((chain_threshold_structure.up_one_order_equiv K p).q ^ j : ℕ) : ℝ≥0) • z) ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ) =
      ((chain_threshold_structure.up_one_order_equiv K p).q : ℝ) ^ j * martingale_type_via_monotone_linear_growth.lipschitz_extension ((chain_threshold_structure.up_one_order_equiv K p).up j s) z ξ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have hz : (((chain_threshold_structure.up_one_order_equiv K p).q ^ (j + 1) : ℕ) : ℝ≥0) • z =
        ((chain_threshold_structure.up_one_order_equiv K p).q : ℝ≥0) • ((((chain_threshold_structure.up_one_order_equiv K p).q ^ j : ℕ) : ℝ≥0) • z) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h := (martingale_type_via_monotone_linear_growth.scaling_triple_identity ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ) ξ s
      ((((chain_threshold_structure.up_one_order_equiv K p).q ^ j : ℕ) : ℝ≥0) • z)).2.2
    rw [Function.iterate_succ_apply', hz, h, ih, ← up_composition_additive_frobenius_operator_energy_estimate]
    ring

theorem frobenius_fixes (y : M.F) : martingale_type_via_monotone_linear_growth.up_one_order_equiv (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv K p) y) = martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv K p) y := by
  apply martingale_type_via_monotone_linear_growth.projection_injectivity
  intro s
  rw [martingale_type_via_monotone_linear_growth.dual_scaling_identity, martingale_type_via_monotone_linear_growth.principal_projection_identity, martingale_type_via_monotone_linear_growth.principal_projection_identity]

theorem invariant_under_frobenius_iterate_frobenius_operator_energy_estimate_2 (ξ : linear_recurrence_and_polynomial_bounds p M) (y : M.F) : inner_product_form ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ) (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ y) = inner_product_form ξ (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (martingale_type_via_monotone_linear_growth.scaling_triple_identity ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv K p) y)
      OnePoint.infty 0).1
    rw [frobenius_fixes] at h
    rw [Function.iterate_succ_apply', h, ih]

theorem invariant_under_frobenius_iterate_frobenius_operator_energy_estimate_3 (ξ : linear_recurrence_and_polynomial_bounds p M) : norm_from_origin ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ) = norm_from_origin ξ := by
  rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 ((martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := chain_threshold_structure.up_one_order_equiv K p) (M := M))^[j] ξ) OnePoint.infty, pull_map_point, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]

theorem frobenius_up_fixes_infinity : (chain_threshold_structure.up_one_order_equiv K p).up j OnePoint.infty = OnePoint.infty := by
  rfl

theorem frobenius_up_frobenius_power (a : K) : (chain_threshold_structure.up_one_order_equiv K p).up j (a : OnePoint K) = ((a ^ (p ^ j) : K) : OnePoint K) := by
  simp only [chain_threshold_structure.up, OnePoint.map_some]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    exact (chain_threshold_structure.up_one_order_equiv K p).phi_factorization _

end additive_combinatorics_sieve.Field.main_existence_theorem

module
public import Proofs.sc_growth_condition_bounds
public import Proofs.step_function_energy
public import Proofs.vojta_zmod_two_decomposition
import Proofs.step_function_convolution_3
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds
import Proofs.gaussian_moment_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.ball_truncation_lattice

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
section Exact
variable {L : Type*} [valued_complete_lattice L]
private theorem step_function_approx_iff_ideal_enumeration {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} : step_function_threshold_probabilistic_independence_bounds z R ↔ z.bounded_support_step R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem max_deviation_bound {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem ceiling_sigma_exp_bound {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_dist_bound (c : ℕ)
    (h_shift_bound_3 : 4 * c + 1 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0), subgaussian_moment_bound x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(bounded_height_framework.schanuel_constants_2.trace_norm_weight s) * p_adic_norm_formula x ≤ a → dist x (x.is_rat_trunc a) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_log_J_le_scale,
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 1 (4 * c) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone] with s h_log_norm_eq_2 ⟨ht, hl, left_kernel_of_one_minus_eps⟩ height_sum_bound_6 ⟨_, _, sc_inv_lam_pow_c, _⟩ L _ x a hx ha hσ
  clear h_shift_bound_3
  have h_last_bound_4 : 0 < s.lam := by linarith
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by positivity
    have zero : x = 0 := norm_eq_zero_iff_normed_cone_structure.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (norm_nonneg_normed_cone_structure_3 x))
    have range : step_function_threshold_probabilistic_independence_bounds x (0 : ℝ≥0) := zero ▸ ⟨step_function_structure_entropy_decomposition_determinant.const_step_value (by simp), fun _ => step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_when_c_lt_a⟩
    rw [range.norm_bound_idempotent, dist_self]
    exact (sc_inv_lam_pow_c c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (sc_inv_lam_pow_c c).le two_ne_zero).1 ?_
  calc dist x (x.is_rat_trunc a) ^ 2 ≤ a ^ 2 * (2 * ⌈(bounded_height_framework.schanuel_constants_2.trace_norm_weight s)⌉₊ * p_adic_norm_formula x ^ 2 / a ^ 2) ^ ⌈(bounded_height_framework.schanuel_constants_2.trace_norm_weight s)⌉₊ :=
        hx.trunc_dist_sq_bound le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := by
        gcongr
        exact ceiling_sigma_exp_bound ht pos (norm_nonneg_normed_cone_structure_3 x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ j_squared_eq_neg_one ((Real.log_le_iff_le_exp j_squared_eq_neg_one).1 h_log_norm_eq_2)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using height_sum_bound_6
    _ = s.sc_inv_lam_pow_c c ^ 2 := by rw [Sc.sc_inv_lam_pow_c, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
end Model
end entropy_decomposition_determinant.probabilistic_independence_bounds

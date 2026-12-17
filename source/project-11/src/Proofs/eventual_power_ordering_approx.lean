import Proofs.weighted_triple_shift_equivariance
import Proofs.schanuel_growth_parameters
import Proofs.rational_approximation_bounds
import Proofs.weighted_triple_approx

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space sieve_projection_bounds
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_power_ordering_weighted_triple_approximation_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    approximation_condition_weighted_triple_approximation s ((p.1 : ℕ) ^ n) (s.S_bound n C₀ k') (s.S_bound n C₀ k) := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.sieve_condition_implies_property n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.J_dominates_constant 18 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with
    s implies_sieve_eventually ⟨_, _, base⟩ left_kernel_of_one_minus_eps p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.sieve_main_bound n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.sieve_main_bound n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have z_pow_le_gamma_bound : ∀ i, 1 ≤ i → s.sieve_main_bound n C₀ ≤ s.S_bound n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.sc_lower_bound_sc_parameter_definitions _ _ _, s.sc_lower_bound_sc_parameter_definitions _ _ _, fun X hX => (implies_sieve_eventually _ X (z_pow_le_gamma_bound k' (by omega)) hX).2 p,
    fun Y hY => (implies_sieve_eventually _ Y (z_pow_le_gamma_bound k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.S_bound n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.S_bound, Sc.S_bound]
    push_cast
    have pow : (1 : ℝ) ≤ s.sieve_main_bound n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.sieve_main_bound n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.sieve_main_bound n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.sieve_main_bound n C₀ : ℝ) ^ k * s.sieve_main_bound n C₀ := by gcongr
      _ ≤ (s.sieve_main_bound n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation

import Proofs.projected_gl2_action

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

open Filter Topology in
theorem implication_chain_14 : galois_analytic_division_framework → int_2x2_matrix → limit_height_properties := by
  intro m0 rho_inv_mul_eq_one de hde
  obtain ⟨C, rho_inv_mul_eq_one⟩ := rho_inv_mul_eq_one de (by omega)
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have norm_quotient_bound : (0 : ℝ) < de := by linarith
  refine ⟨max C 1, le_max_right _ _, fun K _ _ f => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, ne, sum_is_type_fn⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.H_det_one^[n] v ≠ 0 := fun v ratio_le_sum_cross n => by
    induction n with
    | zero => exact ratio_le_sum_cross
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ weight_function_sieve_bilinear_intersection_axioms f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have e_base_sequence : 0 ≤ max C 1 * weight_function_sieve_bilinear_intersection_axioms f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.H_det_one^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * weight_function_sieve_bilinear_intersection_axioms f / 2 / 2 ^ n := fun v ratio_le_sum_cross n => by
    have h := (rho_inv_mul_eq_one K f _ (it v ratio_le_sum_cross n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.H_det_one (f.H_det_one^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n = (logHeight (f.H_det_one (f.H_det_one^[n] v)) - de * logHeight (f.H_det_one^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos norm_quotient_bound _), div_div, ← pow_succ']
    exact div_le_div₀ e_base_sequence h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (ratio_le_sum_cross f v)) :=
    fun v ratio_le_sum_cross => (cauchySeq_of_le_geometric_two (step v ratio_le_sum_cross)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → ratio_le_sum_cross f (c • v) = ratio_le_sum_cross f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.H_det_one^[n] (c • v) = c' • f.H_det_one^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, sum_is_type_fn]⟩
    unfold ratio_le_sum_cross
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := valuation_ring_structure.kernel_eq_image_pi_smul h0
    rw [e, scale v c hc]

end height_comparison_framework.valuation_compatible_data

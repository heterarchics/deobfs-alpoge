import Mathlib
import Proofs.exponential_analytic_properties
import Proofs.power_series_expansion
import Proofs.analytic_log_quotient

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

noncomputable section

theorem theta_shift_by_imaginary (u : ℂ) (y : ℝ) :
    e_anticommutation (u + Complex.I * y) = (Real.exp (-2 * Real.pi * y) : ℂ) * e_anticommutation u := by
  unfold e_anticommutation
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I

theorem exp_neg_two_pi_y_small {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → Real.exp (-2 * Real.pi * y) < ε := by
  obtain ⟨Y, log_height_nonneg_5, hY⟩ := q_parameter_norm_bound hε
  refine ⟨Y, log_height_nonneg_5, fun y hy => ?_⟩
  have h := hY (Complex.I * y) (by simpa using hy)
  rwa [q_param_norm_formula, show (Complex.I * (y : ℂ)).im = y by simp] at h

theorem theta_surjectivity (q : ℂ) (hq : q ≠ 0) (c : ℕ) :
    e_anticommutation (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) = q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have nonvanishing_log_representation : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have key : 2 * (Real.pi : ℂ) * Complex.I * (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.log q + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [nonvanishing_log_representation]
    push_cast
    field_simp
    linear_combination (-(Real.log ‖q‖ : ℂ)) * Complex.I_mul_I
  unfold e_anticommutation
  rw [key, Complex.exp_add, Complex.exp_log hq, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem theta_preimage_in_fundamental_domain {q : ℂ} (hq : q ≠ 0) :
    ∃ u : ℂ, e_anticommutation u = q ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ u.im = -Real.log ‖q‖ / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  by_cases ha : q.arg < 0
  · refine ⟨_, theta_surjectivity q hq 1, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : -(1 / 2 : ℝ) < q.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos ha hπ
      linarith
    · ring
  · refine ⟨_, theta_surjectivity q hq 0, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : 0 ≤ q.arg / (2 * Real.pi) := div_nonneg (not_lt.mp ha) hπ.le
      linarith
    · have : q.arg / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      linarith
    · ring

theorem nonzero_exponential_theta_surjectivity_bounds (e : ℕ+) {f : computable_with_exp_bound} (hf : f ≠ 0) : abs_val e f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hfg, -⟩ := analytic_germ_fundamentals.Lp_has_measurable_rep f
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), fin_succ_is_type_fn f (s ^ (e : ℕ)) = 0 := by
    have h0 := analytic_germ_fundamentals.germ_comp_pow_eq e f
    rw [h] at h0
    filter_upwards [h0.symm.trans expansion_zero] with s hs using hs
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g (s ^ (e : ℕ)) = 0 := by
    filter_upwards [h1, (analytic_germ_fundamentals.tendsto_pow_zero_analytic_germ_fundamentals e (PNat.ne_zero e)).eventually hfg] with s h1 h2
    rw [← h2]
    exact h1
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact hf (analytic_germ_fundamentals.germ_eq_zero_of_vanishes_near_zero f (hfg.trans h3))
  · have h4 := (analytic_germ_fundamentals.pow_tendsto_punctured_zero e (PNat.ne_zero e)).eventually h3
    obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
    exact pfaffian_as_determinant_of_submatrix hs1

theorem bounded_image_under_lift {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (hB : ∀ k, ∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B)
    (hY : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φ k q).im) :
    ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im := by
  classical
  choose matrix_block_diagonal_support hb_cast_k using hB
  choose pair_eliminate h_eliminate h_pair_elim using hY
  obtain ⟨B, hB⟩ := finset_real_valued_bounded_above Finset.univ matrix_block_diagonal_support
  let s : Finset ℝ := insert 1 (Finset.univ.image pair_eliminate)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B, s.min' hs, ?_, fun k q hq =>
    ⟨(hb_cast_k k q hq).trans (hB k (Finset.mem_univ _)), ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact h_eliminate k
  · exact (s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).trans (h_pair_elim k q hq)

def graded_polynomial_tuple_submodule {n : ℕ} (e : Fin n → ℕ) (φ : Fin n → ℂ → ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1))
    (hb : ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im) :
    analytic_data_structure n where
  e := e
  φ := φ
  B := Classical.choose hb
  residual_vector := Classical.choose (Classical.choose_spec hb)
  diff := hd
  bound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).1
  residual_pos := (Classical.choose_spec (Classical.choose_spec hb)).1
  h_residual_bound_2 := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).2

theorem scaled_composition_differentiable_bounded (φ : computable_with_exp_bound) (e' : ℕ) (h : 0 < e' ∨ 0 < (ev φ).im) :
    ∃ combined_construction_result : ℝ, ∀ parameter_y_at_least_one : ℝ, combined_construction_result ≤ parameter_y_at_least_one →
      DifferentiableOn ℂ (fun q => (e' : ℂ) * (Complex.I * parameter_y_at_least_one) +
        fin_succ_is_type_fn φ ((Real.exp (-2 * Real.pi * parameter_y_at_least_one) : ℂ) * q)) (ball 0 1) ∧
      (∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(e' : ℂ) * (Complex.I * parameter_y_at_least_one) +
        fin_succ_is_type_fn φ ((Real.exp (-2 * Real.pi * parameter_y_at_least_one) : ℂ) * q)‖ ≤ B) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((e' : ℂ) * (Complex.I * parameter_y_at_least_one) +
        fin_succ_is_type_fn φ ((Real.exp (-2 * Real.pi * parameter_y_at_least_one) : ℂ) * q)).im := by
  obtain ⟨g, hg, hfg, -⟩ := analytic_germ_fundamentals.Lp_has_measurable_rep φ
  set kronecker_delta_index := fin_succ_is_type_fn φ 0 with kronecker_def
  have hw0 : kronecker_delta_index = ev φ := (analytic_germ_fundamentals.eval_germ_eq_underlying_at_zero φ).symm
  set δ : ℝ := if e' = 0 then kronecker_delta_index.im / 2 else 1 with hδ
  have h_delta : 0 < δ := by
    simp only [hδ]
    split_ifs with he
    · rcases h with h | h
      · omega
      · rw [hw0]
        linarith
    · exact one_pos
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fin_succ_is_type_fn φ) x := by
    filter_upwards [hfg.eventuallyEq_nhds, hg.eventually_analyticAt] with x h1 h2
    exact h2.differentiableAt.congr_of_eventuallyEq h1
  have hcont : ∀ᶠ x in 𝓝 (0 : ℂ), ‖fin_succ_is_type_fn φ x - kronecker_delta_index‖ < δ := by
    have hc0 : ContinuousAt (fin_succ_is_type_fn φ) 0 := hdiff.self_of_nhds.continuousAt
    filter_upwards [hc0.eventually (Metric.ball_mem_nhds kronecker_delta_index h_delta)] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hcont)
  obtain ⟨h_exp_neg_small, -, h_exp_neg_small_2⟩ := exp_neg_two_pi_y_small (lt_min hr one_pos)
  refine ⟨max h_exp_neg_small (|kronecker_delta_index.im| + 2), fun parameter_y_at_least_one hy1 => ?_⟩
  set product_triple_le := Real.exp (-2 * Real.pi * parameter_y_at_least_one) with exp_neg_two_pi
  have rho_cont_diff : product_triple_le < min r 1 := h_exp_neg_small_2 parameter_y_at_least_one (le_trans (le_max_left _ _) hy1)
  have h_delta_bound_7 : 0 < product_triple_le := Real.exp_pos _
  have hmem : ∀ q ∈ ball (0 : ℂ) 1, dist ((product_triple_le : ℂ) * q) 0 < r := by
    intro q hq
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_delta_bound_7]
    rw [mem_ball, dist_zero_right] at hq
    have : product_triple_le * ‖q‖ ≤ product_triple_le * 1 := mul_le_mul_of_nonneg_left hq.le h_delta_bound_7.le
    linarith [min_le_left r 1]
  refine ⟨?_, ⟨‖(e' : ℂ) * (Complex.I * parameter_y_at_least_one)‖ + ‖kronecker_delta_index‖ + δ, fun q hq => ?_⟩, ⟨δ, h_delta, fun q hq => ?_⟩⟩
  · intro q hq
    have h1 := (hball (hmem q hq)).1
    exact ((differentiableAt_const _).add
      (h1.comp q (differentiableAt_id.const_mul _))).differentiableWithinAt
  · have h2 := (hball (hmem q hq)).2
    have h3 : ‖fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q)‖ ≤ ‖kronecker_delta_index‖ + ‖fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q) - kronecker_delta_index‖ := norm_le_insert' _ _
    calc ‖(e' : ℂ) * (Complex.I * parameter_y_at_least_one) + fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q)‖
        ≤ ‖(e' : ℂ) * (Complex.I * parameter_y_at_least_one)‖ + ‖fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have h2 := (hball (hmem q hq)).2
    have h3 : |(fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q) - kronecker_delta_index).im| ≤ ‖fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q) - kronecker_delta_index‖ :=
      Complex.abs_im_le_norm _
    have hasFDeriv_im_of_hasDerivAt : ((e' : ℂ) * (Complex.I * parameter_y_at_least_one) + fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q)).im =
        e' * parameter_y_at_least_one + (fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q)).im := by simp
    rw [hasFDeriv_im_of_hasDerivAt]
    have h4 : kronecker_delta_index.im - δ ≤ (fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q)).im := by
      have h5 := neg_abs_le (fin_succ_is_type_fn φ ((product_triple_le : ℂ) * q) - kronecker_delta_index).im
      rw [Complex.sub_im] at h5 h3
      linarith
    by_cases he : e' = 0
    · have h_delta_prime_bound : δ = kronecker_delta_index.im / 2 := by simp only [hδ, if_pos he]
      rw [h_delta_prime_bound] at h4 ⊢
      rw [he]
      simp only [Nat.cast_zero, zero_mul,      zero_add]
      linarith
    · have h_delta_prime_bound : δ = 1 := by simp only [hδ, if_neg he]
      rw [h_delta_prime_bound] at h4 ⊢
      have he1 : (1 : ℝ) ≤ e'     := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have hy : |kronecker_delta_index.im| + 2 ≤ parameter_y_at_least_one := le_trans (le_max_right _ _) hy1
      have hy0 : 0 ≤ parameter_y_at_least_one := by linarith [abs_nonneg kronecker_delta_index.im]
      nlinarith [neg_abs_le kronecker_delta_index.im, mul_le_mul_of_nonneg_right he1 hy0]

end

end abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

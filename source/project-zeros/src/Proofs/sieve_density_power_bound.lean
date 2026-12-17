module

public import Proofs.additive_combinatorics_sieve_10
public import Proofs.weighted_exponential_kernel
public import Proofs.smooth_cutoff_kernel

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter

theorem set_has_positive_density_lower_bound.dense_set_power_bound {𝒬 : Set ℕ} (h : set_has_positive_density_lower_bound 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, ∃ q ∈ 𝒬, x ^ A ≤ q ∧ (q : ℝ) ≤ x ^ B := by
  classical
  obtain ⟨B, c, hc, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, eventually_ge_atTop 0] with x hx hx0
  by_contra kernel_nonzero_2
  push Not at kernel_nonzero_2
  rw [Finset.sum_eq_zero fun q hq => ?_] at hx
  · linarith
  obtain ⟨hq, h_point⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hq
  exact ((kernel_nonzero_2 q h_point (Nat.ceil_le.1 h1)).not_ge
    ((Nat.le_floor_iff (rpow_nonneg hx0 B)).1 h2)).elim

theorem log_ratio_upper_bound {x δ : ℝ} (hx : 1 ≤ x) (hδ : δ ≤ 1 / 2) :
    (25 / 12 + Real.log x) / x ≤ 49 / 12 * x ^ (-δ) := by
  have hx0 : 0 < x := by linarith
  have nonvanishing_log_representation : Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hx0.le (by norm_num)
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hnum : 25 / 12 + Real.log x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) := by
    rw [div_div_eq_mul_div, div_one] at nonvanishing_log_representation
    linarith
  have hsub : x ^ (1 / 2 : ℝ) / x = x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_sub_one hx0.ne']
    norm_num
  have hmono : x ^ (-(1 / 2) : ℝ) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc (25 / 12 + Real.log x) / x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) / x :=
        div_le_div_of_nonneg_right hnum hx0.le
    _ = 49 / 12 * (x ^ (1 / 2 : ℝ) / x) := by ring
    _ ≤ 49 / 12 * x ^ (-δ) := by rw [hsub]; gcongr

theorem smoothed_ratio_difference_bound {x x' p : ℝ} (hp : 1 ≤ p) (hpx : p ≤ x) (hxx : x ≤ x') :
    integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x' ≤
      (25 / 12 + Real.log x) / x := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x / p := (one_le_div hp0).2 hpx
  have h2 : 1 ≤ x' / p := (one_le_div hp0).2 (hpx.trans hxx)
  rw [antiderivative_log_above_one h1, antiderivative_log_above_one h2]
  have h_log_nonneg_26 : Real.log (x / p) ≤ Real.log x := by
    rw [Real.log_div hx0.ne' hp0.ne']
    linarith [Real.log_nonneg hp]
  have hnn : 0 ≤ (25 / 12 + Real.log (x' / p)) / x' :=
    div_nonneg (by linarith [Real.log_nonneg h2]) (by linarith)
  have : (25 / 12 + Real.log (x / p)) / x ≤ (25 / 12 + Real.log x) / x :=
    div_le_div_of_nonneg_right (by linarith) hx0.le
  linarith

theorem sieve_density_conclusion {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_approx_cond_14 : valid_smoothing_weights sh) {𝒬 : Set ℕ} (valuation_matrix : set_has_positive_density_lower_bound 𝒬) {δ : ℝ} (hδ : 0 < δ) (h_delta_prime_bound : δ ≤ 1 / 2)
    (h : sieve_inequality_with_arbitrary_subset sh 𝒬 δ) : prime_sum_smooth_error_bound δ := by
  classical
  obtain ⟨A, hA1, hCB⟩ := h
  obtain ⟨B, hB⟩ := valuation_matrix.dense_set_power_bound (by linarith : (0 : ℝ) < A)
  obtain ⟨C, hC⟩ := hCB B
  set F := h_approx_cond_14.2.2.toFinset with hF
  set M := ∑ p ∈ F, Real.log p with hM
  have omega1_relation : 0 ≤ M := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨Fintype.card Γ * C + M * (49 / 12), ?_⟩
  filter_upwards [hB, hC, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((F.sup id : ℕ) : ℝ)]
    with x hxB hxC hx2 hxF
  obtain ⟨q, h_point, h_coeff_bounded, h_choose_property⟩ := hxB
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxA : x ≤ x ^ A := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hA1
  have hxq : x ≤ (q : ℝ) := hxA.trans h_coeff_bounded
  have norm_inv_two_rat_le_one : (2 : ℝ) ≤ q := hx2.trans hxq
  have hxx : x ≤ q * x := by nlinarith
  refine ⟨q * x, by nlinarith, fun S hS => ?_⟩
  have h_log_inverse_eq : Real.log (q * x / x) = Real.log q := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
  rw [h_log_inverse_eq]
  set b : ℕ → ℝ := fun p =>
    integrated_cutoff_function (x / p) / x - integrated_cutoff_function (q * x / p) / (q * x) with hb
  have h_log_bound_nonneg_2 : ∀ p ∈ S, 0 ≤ b p := fun p hp =>
    log_ratio_nonneg_subtraction hx1 hxx (Nat.cast_pos.2 (hS p hp).pos)
  have hsplit : ∑ p ∈ S, Real.log p * b p =
      ∑ c, ∑ p ∈ S, sh c p * Real.log p * b p +
        ∑ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have intermediate_claim : ∑ c, ∑ p ∈ S, sh c p * Real.log p * b p ≤
      4 * Real.log q + Fintype.card Γ * C * x ^ (-δ) := by
    refine (Finset.sum_le_sum fun c _ => hxC q h_point h_coeff_bounded h_choose_property c S hS).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hcompl : ∑ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) ≤ M * (49 / 12 * x ^ (-δ)) := by
    have existence_special_eigenvector : ∀ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) ≤
        if p ∈ F then Real.log p * ((25 / 12 + Real.log x) / x) else 0 := by
      intro p hp
      have hpr := hS p hp
      have hlb : 0 ≤ Real.log p * b p := mul_nonneg (Real.log_natCast_nonneg p) (h_log_bound_nonneg_2 p hp)
      have hc := h_approx_cond_14.prime_defect_in_unit_interval p
      simp only [hpr, ite_true] at hc
      split_ifs with uniformizer_prop
      · have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast Finset.le_sup (f := id) uniformizer_prop) hxF
        have hb' : b p ≤ (25 / 12 + Real.log x) / x :=
          smoothed_ratio_difference_bound (by exact_mod_cast hpr.one_lt.le) hpx hxx
        calc (1 - ∑ c, sh c p) * (Real.log p * b p) ≤ 1 * (Real.log p * b p) :=
              mul_le_mul_of_nonneg_right hc.2 hlb
          _ ≤ Real.log p * ((25 / 12 + Real.log x) / x) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left hb' (Real.log_natCast_nonneg p)
      · have h1 : ∑ c, sh c p = 1 := by
          by_contra kernel_nonzero_2
          exact uniformizer_prop (h_approx_cond_14.2.2.mem_toFinset.2 ⟨hpr, kernel_nonzero_2⟩)
        rw [h1, sub_self, zero_mul]
    refine (Finset.sum_le_sum existence_special_eigenvector).trans ?_
    rw [Finset.sum_ite_mem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ =>
      mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (by linarith [Real.log_nonneg hx1]) hx0.le)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (log_ratio_upper_bound hx1 h_delta_prime_bound) omega1_relation
  have hgoal : ∑ p ∈ S, Real.log p * b p ≤
      4 * Real.log q + (Fintype.card Γ * C + M * (49 / 12)) * x ^ (-δ) := by
    rw [hsplit]
    nlinarith [intermediate_claim, hcompl]
  exact hgoal

end additive_combinatorics_sieve

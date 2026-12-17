module

public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open Finset

private theorem sum_range_eq_sum_Icc_when_zero {g : ℕ → ℝ} (h₀ : g 0 = 0) (N : ℕ) :
    ∑ n ∈ range (N + 1), g n = ∑ n ∈ Icc 1 N, g n := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot N.succ_pos, h₀, zero_add]
  rfl

private theorem summable_weighted_by_power_one_third_sixty {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_w_eq : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable (fun n : ℕ => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)) ∧
      ∑' n : ℕ, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
  have house_nonneg_house_function_and_theta_polynomials (n : ℕ) : 0 ≤ |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) := by positivity
  have hrange (N : ℕ) : ∑ n ∈ range N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
    calc _ ≤ ∑ n ∈ range (N + 1), |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun n _ _ =>
            house_nonneg_house_function_and_theta_polynomials n
      _ = ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_range_eq_sum_Icc_when_zero (by simp [hc₀]) N
      _ ≤ M := h_w_eq N
  exact ⟨summable_of_sum_range_le house_nonneg_house_function_and_theta_polynomials hrange, Real.tsum_le_of_sum_range_le house_nonneg_house_function_and_theta_polynomials hrange⟩

private theorem summable_abs_coefficients {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_w_eq : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable fun n => |c n| := by
  refine (summable_weighted_by_power_one_third_sixty hc₀ h_w_eq).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hc₀]
  · exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.2 hn) (by norm_num))

private theorem partial_sum_approximation_bound {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (h_w_eq : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) {Y : ℝ}
    (hY : 1 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, c n - ∑' n, c n| ≤ M * Y ^ (-(1 : ℝ) / 36) := by
  obtain ⟨hg, h_vec_mul_zero_2⟩ := summable_weighted_by_power_one_third_sixty hc₀ h_w_eq
  have habs := summable_abs_coefficients hc₀ h_w_eq
  have h_trace_mem : 0 < Y := one_pos.trans_le hY
  set N := ⌊Y⌋₊
  set g : ℕ → ℝ := fun n => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)
  rw [← sum_range_eq_sum_Icc_when_zero hc₀, ← habs.of_abs.sum_add_tsum_nat_add (N + 1),
    sub_add_cancel_left, abs_neg]
  have htail (k : ℕ) : |c (k + (N + 1))| ≤ g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hlt : Y < ((k + (N + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.lt_floor_add_one Y, (k.cast_nonneg : (0 : ℝ) ≤ k)]
    have house_pow_le_pow_house : Y ^ ((1 : ℝ) / 36) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 36) :=
      Real.rpow_le_rpow h_trace_mem.le hlt.le (by norm_num)
    rw [neg_div, Real.rpow_neg h_trace_mem.le, mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rwa [← div_eq_mul_inv, one_le_div (by positivity)]
  have h_summable_tail : Summable fun k => |c (k + (N + 1))| := (summable_nat_add_iff _).2 habs
  have summable_tail : Summable fun k => g (k + (N + 1)) := (summable_nat_add_iff _).2 hg
  calc |∑' k, c (k + (N + 1))| ≤ ∑' k, |c (k + (N + 1))| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k => c (k + (N + 1))) h_summable_tail
      _ ≤ ∑' k, g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) :=
        Summable.tsum_le_tsum htail h_summable_tail (summable_tail.mul_right _)
      _ = (∑' k, g (k + (N + 1))) * Y ^ (-(1 : ℝ) / 36) := tsum_mul_right
      _ ≤ M * Y ^ (-(1 : ℝ) / 36) := by
        gcongr
        calc ∑' k, g (k + (N + 1)) ≤ ∑' n, g n := by
              rw [← hg.sum_add_tsum_nat_add (N + 1)]
              exact le_add_of_nonneg_left (sum_nonneg fun n _ => by positivity)
          _ ≤ M := h_vec_mul_zero_2

theorem main_theorem_4 : prop_implication_e_weierstrass_curve_modular_arithmetic := by
  intro hmul h_w_eq h_cong_lift h_small_prime_bound f hf
  obtain ⟨hc₀, hc₁, h_mul_le_mul_card⟩ := hmul f hf
  have habs := summable_abs_coefficients hc₀ (h_w_eq f hf)
  have hlocal (p : Nat.Primes) : ∑' e, counting_function_weierstrass_curve_modular_arithmetic f (p ^ e) = local_factor_weierstrass_curve_modular_arithmetic f p := by
    unfold local_factor_weierstrass_curve_modular_arithmetic
    split_ifs with hp
    · have h23 : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by
        have h₂ := p.2.two_le
        have h₄ : (p : ℕ) ≠ 4 := fun h => absurd (h ▸ p.2) (by norm_num)
        omega
      exact (h_small_prime_bound f p h23).1.tsum_eq
    · exact (h_cong_lift f p p.2 (not_lt.1 hp)).1.tsum_eq
  have H_product_rule : HasProd (fun p : Nat.Primes => local_factor_weierstrass_curve_modular_arithmetic f p) (∑' n, counting_function_weierstrass_curve_modular_arithmetic f n) := by
    simpa only [hlocal] using EulerProduct.eulerProduct_hasProd hc₁
      (fun {m n} h => h_mul_le_mul_card m n h) (by simpa only [Real.norm_eq_abs] using habs) hc₀
  refine ⟨H_product_rule.multipliable, fun Y hY => ?_⟩
  rw [H_product_rule.tprod_eq]
  exact partial_sum_approximation_bound hc₀ (h_w_eq f hf) hY

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

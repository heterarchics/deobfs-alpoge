module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open Finset Real

private noncomputable def inverse_max_one_sq (a : ℤ) : ℝ := (max 1 ((a : ℝ) ^ 2))⁻¹

private lemma inverse_max_one_sq_nonneg (a : ℤ) : 0 ≤ inverse_max_one_sq a := by
  unfold inverse_max_one_sq
  positivity

private lemma inv_sq_eq_one_over_sq {a : ℤ} (ha : a ≠ 0) : inverse_max_one_sq a = 1 / (a : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs ha)
  rw [inverse_max_one_sq, max_eq_right this, one_div]

private lemma basel_problem_sum : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

private lemma has_sum_helper_one_plus_two_basel : HasSum inverse_max_one_sq (1 + π ^ 2 / 6 + π ^ 2 / 6) := by
  refine HasSum.of_nat_of_neg_add_one ((hasSum_nat_add_iff' 1).mp ?_) ?_
  · convert basel_problem_sum using 1
    · ext n
      rw [inv_sq_eq_one_over_sq (by omega)]
      push_cast
      ring
    · simp [inverse_max_one_sq]
  · convert basel_problem_sum using 1
    ext n
    rw [inv_sq_eq_one_over_sq (by omega)]
    push_cast
    ring

private lemma norm_pow_inv_le_product (n : Fin 2 → ℤ) {k : ℕ} (hk : 4 ≤ k) :
    (‖n‖ ^ k)⁻¹ ≤ inverse_max_one_sq (n 0) * inverse_max_one_sq (n 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [zero_pow (by omega : k ≠ 0)] using
      mul_nonneg (inverse_max_one_sq_nonneg 0) (inverse_max_one_sq_nonneg 0)
  have hle (i : Fin 2) : |(n i : ℝ)| ≤ ‖n‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ ‖n‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact (show (1 : ℝ) ≤ |(n i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans (hle i)
  have hsq (i : Fin 2) : max 1 ((n i : ℝ) ^ 2) ≤ ‖n‖ ^ 2 := by
    refine max_le (one_le_pow₀ house_one_le_one_house_function_and_theta_polynomials) ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have H_product_rule : max 1 ((n 0 : ℝ) ^ 2) * max 1 ((n 1 : ℝ) ^ 2) ≤ ‖n‖ ^ k :=
    calc _ ≤ ‖n‖ ^ 2 * ‖n‖ ^ 2 := mul_le_mul (hsq 0) (hsq 1) (by positivity) (by positivity)
      _ = ‖n‖ ^ 4 := by ring
      _ ≤ ‖n‖ ^ k := pow_le_pow_right₀ house_one_le_one_house_function_and_theta_polynomials hk
  rw [inverse_max_one_sq, inverse_max_one_sq, ← mul_inv]
  exact inv_anti₀ (by positivity) H_product_rule

private lemma sum_helper_bounded_by_five (s : Finset ℤ) : ∑ a ∈ s, inverse_max_one_sq a ≤ 5 := by
  refine (sum_le_hasSum s (fun a _ ↦ inverse_max_one_sq_nonneg a) has_sum_helper_one_plus_two_basel).trans ?_
  nlinarith [pi_lt_d2, pi_pos]

theorem sum_inv_norm_pow_le_25_diophantine_approximation_and_torsion_3 : sum_inv_norm_pow_le_25_diophantine_approximation_and_torsion_2 := by
  intro k hk
  refine Real.tsum_le_of_sum_le (fun n ↦ by positivity) fun s ↦ ?_
  let pair : (Fin 2 → ℤ) → ℤ × ℤ := fun n ↦ (n 0, n 1)
  have hinj : Set.InjOn pair s := fun a _ b _ h ↦ by
    simp only [pair, Prod.mk.injEq] at h
    funext i
    fin_cases i
    exacts [h.1, h.2]
  have hsub : s.image pair ⊆ s.image (· 0) ×ˢ s.image (· 1) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hn, mem_image_of_mem _ hn⟩
  calc ∑ n ∈ s, (‖n‖ ^ k)⁻¹ ≤ ∑ n ∈ s, inverse_max_one_sq (n 0) * inverse_max_one_sq (n 1) :=
        sum_le_sum fun n _ ↦ norm_pow_inv_le_product n hk
    _ = ∑ p ∈ s.image pair, inverse_max_one_sq p.1 * inverse_max_one_sq p.2 := 
        (sum_image (f := fun p : ℤ × ℤ ↦ inverse_max_one_sq p.1 * inverse_max_one_sq p.2) hinj).symm
    _ ≤ ∑ p ∈ s.image (· 0) ×ˢ s.image (· 1), inverse_max_one_sq p.1 * inverse_max_one_sq p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (inverse_max_one_sq_nonneg _) (inverse_max_one_sq_nonneg _)
    _ = (∑ a ∈ s.image (· 0), inverse_max_one_sq a) * ∑ b ∈ s.image (· 1), inverse_max_one_sq b := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 5 * 5 := mul_le_mul (sum_helper_bounded_by_five _) (sum_helper_bounded_by_five _)
        (sum_nonneg fun a _ ↦ inverse_max_one_sq_nonneg a) (by norm_num)
    _ = 25 := by norm_num

end valuation_height_bounds_4.diophantine_approximation_and_torsion

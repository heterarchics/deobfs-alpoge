module
public import Proofs.diophantine_approximation_3

@[expose] public section

namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

open MvPolynomial

theorem exp_bound_from {x : ℤ} {A : ℝ} (h : negation_vector x ≤ A) : |(x : ℝ)| ≤ Real.exp A :=
  (le_max_right _ _).trans
    ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left 1 |(x : ℝ)|))).1 h)

theorem mv_poly_degree_support_bound_filtered_submodule_main_theorem {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
    (hF : F.totalDegree ≤ k) {d : ι →₀ ℕ} (hd : d ∈ F.support) : ∑ i, d i ≤ k := by
  have h1 := le_totalDegree hd
  have h2 : d.sum (fun _ e => e) = ∑ i, d i := Finsupp.sum_fintype d _ (fun _ => rfl)
  omega

theorem monomial_product_exp_bound_filtered_submodule_main_theorem {ι : Type} [Fintype ι] (z : ι → ℤ) (d : ι →₀ ℕ) (k : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ Real.exp B) (hd : ∑ i, d i ≤ k) :
    |∏ i, (z i : ℝ) ^ d i| ≤ Real.exp (k * B) := by
  rw [Finset.abs_prod]
  calc ∏ i, |(z i : ℝ) ^ d i| ≤ ∏ i, Real.exp B ^ d i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
    _ = Real.exp ((∑ i, d i : ℕ) * B) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
    _ ≤ Real.exp (k * B) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hB)

theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
    (hF : F.totalDegree ≤ k) : F.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have h : F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
    · intro d hd
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have h1 := mv_poly_degree_support_bound_filtered_submodule_main_theorem hF (hd : d ∈ F.support)
      have h2 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro a _ b _ hab
      exact DFunLike.coe_injective hab
  simpa [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ] using h

theorem univariate_poly_eval_bound {ι : Type} [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ)
    (hF : F.totalDegree ≤ k) (hB : 0 ≤ B) (hc : ∀ a, negation_vector (F.coeff a) ≤ A) (hz : ∀ l, negation_vector (z l) ≤ B) :
    |(eval z F : ℝ)| ≤ F.support.card * Real.exp (A + k * B) := by
  have h : (eval z F : ℝ) = ∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, (z i : ℝ) ^ d i := by
    simp only [eval_eq', Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow]
  rw [h]
  calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, (z i : ℝ) ^ d i|
      ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, (z i : ℝ) ^ d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ F.support, Real.exp (A + k * B) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul, Real.exp_add]
        exact mul_le_mul (exp_bound_from (hc d))
          (monomial_product_exp_bound_filtered_submodule_main_theorem z d k B hB (fun l => exp_bound_from (hz l)) (mv_poly_degree_support_bound_filtered_submodule_main_theorem hF hd))
          (abs_nonneg _) (Real.exp_pos _).le
    _ = F.support.card * Real.exp (A + k * B) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem factorial_power_bound_result : eval_bound_degree_k := by
  intro ι _ F z k A B hF hA hB hc hz
  have hE := univariate_poly_eval_bound F z k A B hF hB hc hz
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcard : (F.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ Fintype.card ι := by
    exact_mod_cast mv_poly_support_card_bound_height_and_support_cardinality_bounds hF
  have from_membership : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ Fintype.card ι := one_le_pow₀ (by linarith)
  have hAB : 0 ≤ A + k * B := by have := mul_nonneg transition_matrix_existence hB; linarith
  have h_poly_ineq_2 : (1 : ℝ) ≤ Real.exp (A + k * B) := Real.one_le_exp hAB
  have hM : max 1 |(eval z F : ℝ)| ≤ ((k : ℝ) + 1) ^ Fintype.card ι * Real.exp (A + k * B) := by
    apply max_le
    · nlinarith
    · exact hE.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ Fintype.card ι := by positivity
  have nonvanishing_log_representation : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    linarith
  have hN : (Fintype.card ι : ℝ) * Real.log ((k : ℝ) + 1) ≤ Fintype.card ι * k :=
    mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)
  unfold negation_vector
  calc Real.log (max 1 |(eval z F : ℝ)|)
      ≤ Real.log (((k : ℝ) + 1) ^ Fintype.card ι * Real.exp (A + k * B)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hM
    _ = Fintype.card ι * Real.log ((k : ℝ) + 1) + (A + k * B) := by
        rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    _ ≤ A + k * B + k * Fintype.card ι := by linarith

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

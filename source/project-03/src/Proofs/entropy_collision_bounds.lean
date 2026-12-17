module
public import Proofs.uniform_approximation_chain
public import Proofs.entropy_mutual_information_2
public import Proofs.product_measure_weight_bounds
public import Proofs.entropy_bound_inequality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Real

private lemma epsilon_exponential_inequality (ε : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) :
    ε ^ 2 * Real.exp (-22 / ε) / 100 * (1 - Real.log (ε ^ 2 * Real.exp (-22 / ε) / 100)) +
        ε ^ 2 * Real.exp (-22 / ε) / 100 * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) := by
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have exp_nilpotent_intertiner : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have kappa_pos : 0 < κ := by positivity
  have h_log_card_le : Real.log κ = 2 * Real.log ε + -22 / ε - Real.log 100 := by
    rw [hκ, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) exp_nilpotent_intertiner.ne',
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have log_eta_identity : 1 - ε⁻¹ ≤ Real.log ε := Real.one_sub_inv_le_log_of_pos hε
  have lam_ge_hundred : Real.log 100 ≤ 7 * Real.log 2 := by
    have h7 : (7 : ℝ) * Real.log 2 = Real.log (2 ^ 7) := by
      rw [Real.log_pow]
      norm_num
    rw [h7]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 epsilon_minus_one_mem
  have hbound : 1 - Real.log κ + Real.log 2 ≤ 31 * ε⁻¹ := by
    rw [h_log_card_le]
    have : (-22 : ℝ) / ε = -22 * ε⁻¹ := by ring
    rw [this]
    nlinarith
  have hmono : Real.exp (-22 / ε) ≤ Real.exp (-21 / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hε.le)
  have heq : κ * (31 * ε⁻¹) = 31 / 100 * ε * Real.exp (-22 / ε) := by
    rw [hκ]
    field_simp
  calc κ * (1 - Real.log κ) + κ * Real.log 2 = κ * (1 - Real.log κ + Real.log 2) := by ring
    _ ≤ κ * (31 * ε⁻¹) := mul_le_mul_of_nonneg_left hbound kappa_pos.le
    _ = 31 / 100 * ε * Real.exp (-22 / ε) := heq
    _ ≤ ε / 2 * Real.exp (-21 / ε) := by nlinarith [Real.exp_pos (-21 / ε)]

theorem exists_bound_for_small_epsilon (ε : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) :
    product_entropy_bound_with_collision ε (ε ^ 2 * Real.exp (-22 / ε) / 100) := by
  have h_4 : product_entropy_small_sum_bound := entropy_axioms_imply_product_small_sum_bound main_entropy_theorem
  have h_intro_vars_2 : product_entropy_explicit_bound := entropy_axioms_implies_product_bound_alias main_entropy_theorem
  unfold product_entropy_bound_with_collision
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have exp_nilpotent_intertiner : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have h_poly_ineq_3 : Real.exp (-22 / ε) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 22 / ε := by positivity
    rw [neg_div]
    linarith)
  have kappa_pos : 0 < κ := by positivity
  have kappa_le_eps_sq : κ ≤ ε ^ 2 / 100 := by
    rw [hκ]
    nlinarith [sq_nonneg ε]
  have h_kappa_le_quarter : κ ≤ 1 / 4 := by nlinarith
  have half_pow_sq : Real.sqrt κ ≤ ε / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_indicator_eval
  by_cases hH : μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be < Real.exp (-21 / ε)
  · exact h_4 ε hε epsilon_minus_one_mem μ₁ μ₂ x al y be W h₁ h₂ hW hH
  · push Not at hH
    have hL := h_intro_vars_2 κ kappa_pos h_kappa_le_quarter μ₁ μ₂ x al y be W h₁ h₂ hW h_indicator_eval
    have hT : κ * (1 - Real.log κ) + κ * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) :=
      epsilon_exponential_inequality ε hε epsilon_minus_one_mem
    have h_h_pos : 0 ≤ μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be := le_trans (Real.exp_pos _).le hH
    have hS : Real.sqrt κ * (μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be) ≤
        ε / 2 * (μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be) :=
      mul_le_mul_of_nonneg_right half_pow_sq h_h_pos
    have hE : ε / 2 * Real.exp (-21 / ε) ≤ ε / 2 * (μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    linarith


theorem bound_monotone_decrease_entropy_density_shifted_bounds {ε κ κ' : ℝ} (h : product_entropy_bound_with_collision ε κ) (hκ : κ' ≤ κ) : product_entropy_bound_with_collision ε κ' := by
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_indicator_eval
  exact h μ₁ μ₂ x al y be W h₁ h₂ hW (h_indicator_eval.trans hκ)

theorem exponential_dominates_polynomial (s : ℕ) (ε : ℝ) (epsilon_minus_one_mem : ε ≤ 1) (w_nhds_subset : 1 ≤ ε * s) :
    1 / (2 : ℝ) ^ (50 * s) ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  have linear_le_tower := Real.log_two_gt_d9
  have exp_nilpotent_intertiner : 1 / (2 : ℝ) ^ (32 * s) ≤ Real.exp (-22 / ε) := by
    have e : (1 : ℝ) / 2 ^ (32 * s) = Real.exp (-(((32 * s : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [e, Real.exp_le_exp]
    have h1 : 1 / ε ≤ s := by rw [div_le_iff₀ hε0]; linarith
    have h2 : -22 / ε = -22 * (1 / ε) := by ring
    rw [h2]
    push_cast
    nlinarith
  have logHeight_nat_bound : 100 * s ^ 2 ≤ 2 ^ (18 * s) := by
    have h1 : s ^ 2 ≤ 2 ^ (2 * s) := by
      rw [pow_mul', pow_two, pow_two]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    have h_one_le_s : 1 ≤ s := by exact_mod_cast hs1
    calc 100 * s ^ 2 ≤ 2 ^ 7 * 2 ^ (2 * s) := Nat.mul_le_mul (by norm_num) h1
      _ = 2 ^ (7 + 2 * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (18 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have finrank_eq_3 : 100 * (s : ℝ) ^ 2 ≤ 2 ^ (18 * s) := by exact_mod_cast logHeight_nat_bound
  have hsq : 1 / (s : ℝ) ^ 2 ≤ ε ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  calc 1 / (2 : ℝ) ^ (50 * s) = 1 / (2 ^ (18 * s) * 2 ^ (32 * s)) := by
        rw [← pow_add]; ring_nf
    _ ≤ 1 / (100 * (s : ℝ) ^ 2 * 2 ^ (32 * s)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right finrank_eq_3 (by positivity))
    _ = 1 / (s : ℝ) ^ 2 * (1 / 2 ^ (32 * s)) / 100 := by field_simp
    _ ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by gcongr

theorem uniform_approximation_main_result : uniform_approximation_statement := by
  intro s ε epsilon_minus_one_mem w_nhds_subset
  have hε0 : 0 < ε := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  exact @bound_monotone_decrease_entropy_density_shifted_bounds ε _ _ (exists_bound_for_small_epsilon ε hε0 epsilon_minus_one_mem) (exponential_dominates_polynomial s ε epsilon_minus_one_mem w_nhds_subset)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity

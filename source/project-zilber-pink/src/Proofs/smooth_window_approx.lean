module
public import Proofs.diophantine_approximation_majorant
public import Proofs.dense_convolution
public import Proofs.piecewise_linear_bump
public import Proofs.additive_combinatorics_sieve_14
public import Proofs.prime_weighted_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def normalized_trapezoid_window (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem sieve_weight_transfer (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G L l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    ultrafilter_growth_data ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (normalized_trapezoid_window η (μ / l)).toNNReal)
      (fun _ => q) (l * L ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := main_construction_data_additive_combinatorics_sieve.prime_weighted_construction c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω S G L l η q q₁ _ _ U hreg hL sl_condition hPL hLc h_finrank_le_s h_smooth_number_bound rat_smul_apply h_remaining_5 h_intro_108 hη h_exp_eta_le t_inv_sq_le hl hP h_good_regime h_norm_le hq₁
    h_chi_mul_2 extension_defect h_u_first h
  have h_height_bound_10 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have complexification_tensor_lift_2 : (1 : ℝ) ≤ L := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have h_l_sq_le_s_2 : 10000 * L ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have h_algebra_map_mem_2 : L ≤ S := by nlinarith
  have h_pow_le_s : L ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ complexification_tensor_lift_2 (by omega)) hLc
  have one_le_pow_5 : (1 : ℝ) ≤ L ^ c₁ := one_le_pow₀ complexification_tensor_lift_2
  have s_le_l : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_smooth_number_bound
  have h_self_pow : 2 * S ^ 30 ≤ l := by
    have t_pow_bound_2 : (2 : ℝ) ≤ S ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * S ^ 30 ≤ S ^ 30 * S ^ 30 := by nlinarith
      _ = S ^ 60 := by ring
      _ ≤ l := h_smooth_number_bound
  have h_last_component_25 : (q₁ : ℝ) = q * ⌈S ^ 20⌉₊ := by rw [hq₁]; push_cast; ring
  have h_eq_q : (q : ℝ) * S ^ 20 ≤ q₁ := by
    rw [h_last_component_25]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have p_s_power_bound : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁ := by
    intro P hP'
    have h1 := h_norm_le P hP'
    have h_pow_le_pow_30 : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 h_pow_le_pow_30
      _ ≤ q₁ := h_eq_q
  obtain ⟨f, hfm, hfb, hf, height_bound_8⟩ := hc₁ w ω S G L l η q₁ U hreg hL sl_condition hPL h_pow_le_s h_finrank_le_s h_smooth_number_bound rat_smul_apply h_remaining_5 h_intro_108 hη h_exp_eta_le
    t_inv_sq_le hl hP p_s_power_bound h_chi_mul_2 extension_defect h_u_first h
  have h_eta_in_set : 1 / η ≤ S := t_inv_sq_le.trans h_algebra_map_mem_2
  have nonvanishing_log_representation : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_algebra_map_mem_2
  have h_param_constraints_6 : parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_intro_108, fun P hP' => ?_⟩
    have := p_s_power_bound P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_pow_le_pow_30 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have linear_le_tower : l ^ 2 ≤ G := rat_smul_apply
  have h_last_bound_4 : (0 : ℝ) ≤ l := by linarith
  have h_large_prime : l * L ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left h_pow_le_s h_last_bound_4
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 h_last_bound_4
  have hB : l * L ^ c₁ ≤ G := by nlinarith
  have hB' : l * L ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have h_reg_cond : L ≤ L ^ 2 := by nlinarith
  have h_seven_o_two_l_le_s : 702 * L ≤ S := by linarith [h_l_sq_le_s_2, h_reg_cond, sq_nonneg L]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have h_ineq_72 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have coroot_commutes_with_other_e : 700 / S + 2 / S ≤ 1 := by rw [h_ineq_72, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [h_ineq_72]
    have h1 : 1 / η * (702 / S) ≤ L * (702 / S) := by
      apply mul_le_mul_of_nonneg_right t_inv_sq_le; positivity
    have h2 : L * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := main_construction_data_additive_combinatorics_sieve.field_condition_transfer (l := l) hreg hη h_exp_eta_le h_eta_in_set nonvanishing_log_representation h_good_regime h_param_constraints_6 h_eq_q hfm hfb hf hB hB' he coroot_commutes_with_other_e hce
    height_bound_8
  have existence_special_eigenvector : (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (normalized_trapezoid_window η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (piecewise_linear_kernel η (μ / l)).toNNReal := rfl
  rw [existence_special_eigenvector]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith
    have h_log_height_nonneg_3 : (0 : ℝ) ≤ l * L ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * L ^ c₁ := le_trans h_self_pow (le_mul_of_one_le_right h_last_bound_4 one_le_pow_5)
    have h2 : l * L ^ c₁ * 2 ≤ l * L ^ c₁ * L ^ 2 := mul_le_mul_of_nonneg_left hL2 h_log_height_nonneg_3
    have h3 : l * L ^ c₁ + 2 * S ^ 30 ≤ l * L ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * L ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * L ^ (c₁ + 2)) := by gcongr
      _ = l * L ^ (c₁ + 2) / η := by ring
  · have h_cc_nonzero : 0 < η := hη
    have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end additive_combinatorics_sieve

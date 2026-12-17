module
public import Proofs.galois_field_major_prop
public import Proofs.smooth_window_approx
public import Proofs.galois_prime_counting
public import Proofs.field_condition_transfer

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

set_option maxHeartbeats 800000 in
theorem sieve_weight_transfer (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 2 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → (∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure) →
    AuxiliaryDataStructure ^ c ≤ S → 100 * AuxiliaryDataStructure ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ AuxiliaryDataStructure → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) β (fun _ => q₁) (l * AuxiliaryDataStructure ^ c₀) (200 / S) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (normalized_trapezoid_window η (μ / l)).toNNReal) β
      (fun _ => q) (l * AuxiliaryDataStructure ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := main_construction_data_additive_combinatorics_sieve.prime_weighted_construction L c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω β S G AuxiliaryDataStructure l η q q₁ _ _ U hreg supported_by_k_3 hL sl_condition hPL hLc h_finrank_le_s h_smooth_number_bound rat_smul_apply h_remaining_5 h_intro_108 hη h_exp_eta_le t_inv_sq_le hl hP h_good_regime h_norm_le
    hq₁ h_chi_mul_2 extension_defect h_u_first h
  have h_height_bound_10 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have complexification_tensor_lift_2 : (1 : ℝ) ≤ AuxiliaryDataStructure := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have h_l_sq_le_s_2 : 10000 * AuxiliaryDataStructure ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have h_algebra_map_mem_2 : AuxiliaryDataStructure ≤ S := by nlinarith
  have h_pow_le_s : AuxiliaryDataStructure ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ complexification_tensor_lift_2 (by omega)) hLc
  have one_le_pow_5 : (1 : ℝ) ≤ AuxiliaryDataStructure ^ c₁ := one_le_pow₀ complexification_tensor_lift_2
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
  obtain ⟨f, hfm, hfb, hf, height_bound_8⟩ := hc₁ w ω β S G AuxiliaryDataStructure l η q₁ U hreg supported_by_k_3 hL sl_condition hPL h_pow_le_s h_finrank_le_s h_smooth_number_bound rat_smul_apply h_remaining_5 h_intro_108
    hη h_exp_eta_le t_inv_sq_le hl hP p_s_power_bound h_chi_mul_2 extension_defect h_u_first h
  have h_eta_in_set : 1 / η ≤ S := t_inv_sq_le.trans h_algebra_map_mem_2
  have nonvanishing_log_representation : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_algebra_map_mem_2
  have h_param_constraints_6 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_intro_108, fun P hP' => ?_⟩
    have := p_s_power_bound P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_pow_le_pow_30 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have h_last_bound_4 : (0 : ℝ) ≤ l := by linarith
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 h_last_bound_4
  have h_large_prime : l * AuxiliaryDataStructure ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left h_pow_le_s h_last_bound_4
  have hB : l * AuxiliaryDataStructure ^ c₁ ≤ G := by nlinarith
  have hB' : l * AuxiliaryDataStructure ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have h_reg_cond : AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ 2 := by nlinarith
  have h_seven_o_two_l_le_s : 702 * AuxiliaryDataStructure ≤ S := by linarith [h_l_sq_le_s_2, h_reg_cond, sq_nonneg AuxiliaryDataStructure]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have h_ineq_72 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have coroot_commutes_with_other_e : 700 / S + 2 / S ≤ 1 := by rw [h_ineq_72, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [h_ineq_72]
    have h1 : 1 / η * (702 / S) ≤ AuxiliaryDataStructure * (702 / S) := by
      apply mul_le_mul_of_nonneg_right t_inv_sq_le; positivity
    have h2 : AuxiliaryDataStructure * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := main_construction_data_additive_combinatorics_sieve.field_condition_transfer (l := l) hreg hη h_exp_eta_le h_eta_in_set nonvanishing_log_representation h_good_regime h_param_constraints_6 h_eq_q hfm hfb hf hB hB' he coroot_commutes_with_other_e
    hce height_bound_8
  have existence_special_eigenvector : (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (normalized_trapezoid_window η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (piecewise_linear_kernel η (μ / l)).toNNReal := rfl
  rw [existence_special_eigenvector]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ AuxiliaryDataStructure ^ 2 := by nlinarith
    have h_log_height_nonneg_3 : (0 : ℝ) ≤ l * AuxiliaryDataStructure ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * AuxiliaryDataStructure ^ c₁ := le_trans h_self_pow (le_mul_of_one_le_right h_last_bound_4 one_le_pow_5)
    have h2 : l * AuxiliaryDataStructure ^ c₁ * 2 ≤ l * AuxiliaryDataStructure ^ c₁ * AuxiliaryDataStructure ^ 2 := mul_le_mul_of_nonneg_left hL2 h_log_height_nonneg_3
    have h3 : l * AuxiliaryDataStructure ^ c₁ + 2 * S ^ 30 ≤ l * AuxiliaryDataStructure ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * AuxiliaryDataStructure ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * AuxiliaryDataStructure ^ (c₁ + 2)) := by gcongr
      _ = l * AuxiliaryDataStructure ^ (c₁ + 2) / η := by ring
  · have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    have h_sub_ne_zero : (702 : ℝ) + η ≤ 900 := by linarith only [h_exp_eta_le]
    have eta_s_nonneg : (0 : ℝ) ≤ η * S := mul_nonneg hη.le hS0.le
    exact div_le_div_of_nonneg_right h_sub_ne_zero eta_s_nonneg

end additive_combinatorics_sieve.Field.field_galois_approximation

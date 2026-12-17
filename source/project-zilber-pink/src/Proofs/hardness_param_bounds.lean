module
public import Proofs.sieve_parameter_constraints
public import Proofs.clamped_ramp_bounds
public import Proofs.diophantine_approximation_majorant
public import Proofs.kernel_weight_conditions
public import Proofs.sieve_weight_positivity
public import Proofs.amplification_covering_step
public import Proofs.weighted_log_bounds
public import Proofs.gamma_sequence_weight_bound
public import Proofs.antitone_gamma_e_bound
public import Proofs.sieve_sum_log_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace sieve_sum_log_bounds
open additive_combinatorics_sieve.CoefficientData


theorem hardness_reduction_transfer {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} (hreg : ultrafilter_growth_data ω S G) (h_one_le_pow_19 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_nonneg_val_2 : 0 < wd)
    (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (h_complexity_bounds : parameter_size_constraints_complexity_degree_bounds ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (h_param_constraints_6 : parameter_size_constraints_complexity_degree_bounds ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (monic_proof : (h : ℝ) ≤ 14 * m) (h_mem_filter_5 : (m : ℝ) ^ 50 ≤ S)
    (h_mem_ideal : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (h_ideal_gen_prop : T ≤ G / 2)
    (h_pow_nonneg_7 : 4 * S ^ 47 ≤ wd) (h_nonneg_m_l : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (has_fderiv_series : w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (sieve_sum_expression m k wd r μ i).toNNReal) (fun _ => q₁) H₀ e₀) :
    w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd r μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have h_height_bound_10 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_one_le_pow_19
  have hm0 : (0 : ℝ) < m := by linarith
  have h_cubed_le_g : S ^ 50 ≤ G := hreg.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_mem_filter_5
  have m_le_s : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := threshold_at_least_two_sieve_sum_log_bounds h_one_le_pow_19
  have hmw : (12 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m) ∧ (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by
    have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at h_one_le_pow_19 ⊢; linarith)
    unfold four_times_b_plus_one
    constructor
    · exact_mod_cast (show 12 ≤ 4 * (m_div_four_minus_one m + 1) by omega)
    · exact_mod_cast (show 4 * (m_div_four_minus_one m + 1) ≤ m by unfold m_div_four_minus_one; omega)
  have h_defect_lower_bound : 1 ≤ six_log_four_b_plus_one (m_div_four_minus_one m) := by
    unfold six_log_four_b_plus_one
    have h1 : Real.log 2 ≤ Real.log (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) := Real.log_le_log (by norm_num) (by linarith [hmw.1])
    have := Real.log_two_gt_d9
    linarith
  have log_sum_height_bound : six_log_four_b_plus_one (m_div_four_minus_one m) ≤ S := by
    unfold six_log_four_b_plus_one
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < four_times_b_plus_one (m_div_four_minus_one m) by linarith [hmw.1])
    have h2 : 6 * (m : ℝ) ≤ S := by
      have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
      linarith [hmp 2 (by norm_num)]
    linarith [hmw.2]
  have h4_def : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply fourth_root_bound_sieve_sum_log_bounds (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, decreasing_truncated_sequence_prop (2 * m) ((fun (_ : Nat.Primes) i μ => (sieve_sum_expression m k wd r μ i).toNNReal) P) :=
    fun _ _ => decreasing_truncated_seq_nonneg_result h_one_le_pow_19 hk h_nonneg_val_2 hr0
  have a_bounded_by_theta : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (sieve_sum_expression m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ six_log_four_b_plus_one (m_div_four_minus_one m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (sieve_sum_expression_nonneg m k wd r μ i)]
    exact partial_sieve_sum_bounded_by_log_threshold h_one_le_pow_19 hk h_nonneg_val_2 hr0 μ i
  have h_pow_bound_9 : (h : ℝ) * S ^ 46 ≤ S ^ 47 := by
    rw [pow_succ S 46, mul_comm (S ^ 46)]
    have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
    exact mul_le_mul_of_nonneg_right (by linarith [hmp 2 (by norm_num)]) (by positivity)
  have h_pow_le_15 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_pow_inequality_2 : 4 * S ^ 47 ≤ S ^ 50 := by
    rw [show S ^ 50 = S ^ 3 * S ^ 47 by ring]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h_height_bound_10 3)) (by positivity)
  have hB : H₀ + h * S ^ 46 ≤ G := by linarith
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have h1 : 3 * (h : ℝ) / S ≤ 42 * (m : ℝ) ^ 2 / S := by
      apply div_le_div_of_nonneg_right _ hS0.le
      have := mul_le_mul_of_nonneg_left hm1 hm0.le
      linarith
    have h2 : 9200 * (m : ℝ) ^ 2 / S + 42 * (m : ℝ) ^ 2 / S = 9242 * (m : ℝ) ^ 2 / S := by ring
    linarith
  have eight_le_e : (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2)]
  have iterate_lower_bound_3 : 18485 * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 9 := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show (18485 : ℝ) ≤ m by linarith) (pow_pos hm0 8).le
    linarith
  have he : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 1 := by
    have h1 : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans eight_le_e
    have h2 : 18484 * (m : ℝ) ^ 8 / S ≤ 1 := by
      rw [div_le_one hS0]; linarith [hmp 9 (by norm_num)]
    linarith
  have hL := amplification_step w hreg h4_def h_defect_lower_bound log_sum_height_bound hq₁ h_complexity_bounds h_param_constraints_6 ha a_bounded_by_theta hB he has_fderiv_series
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd r μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (sieve_sum_expression m k wd r μ i).toNNReal) P i μ : ℝ) / six_log_four_b_plus_one (m_div_four_minus_one m) - α))) := by
    funext P α i μ
    rw [toNNReal_min_formula]
    simp only [Real.coe_toNNReal _ (sieve_sum_expression_nonneg m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine monotone_in_B_e hL ?_ ?_
  · have hsum : H₀ + h * S ^ 46 ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left h_nonneg_m_l h_nonneg_val_2.le
      linarith
    have h_log_height_nonneg_3 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left h_nonneg_m_l h_nonneg_val_2.le
      linarith
    calc (2 : ℝ) ^ h / six_log_four_b_plus_one (m_div_four_minus_one m) * (H₀ + h * S ^ 46)
        ≤ (2 : ℝ) ^ h / six_log_four_b_plus_one (m_div_four_minus_one m) * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) h_defect_lower_bound) h_log_height_nonneg_3
      _ = (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  · have h1 : (2 : ℝ) ^ h / six_log_four_b_plus_one (m_div_four_minus_one m) * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
      have h_e_eq_zero : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2 / S := by positivity
      calc (2 : ℝ) ^ h / six_log_four_b_plus_one (m_div_four_minus_one m) * (e₀ + 3 * h / S)
          ≤ (2 : ℝ) ^ h / six_log_four_b_plus_one (m_div_four_minus_one m) * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) h_defect_lower_bound) h_e_eq_zero
        _ ≤ 18484 * (m : ℝ) ^ 8 / S := eight_le_e
    have h2 : 18484 * (m : ℝ) ^ 8 / S + 1 / S ≤ (m : ℝ) ^ 9 / S := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hS0.le
      have : (1 : ℝ) ≤ (m : ℝ) ^ 8 := one_le_pow₀ hm1
      linarith
    have h3 : (m : ℝ) ^ 9 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hS0 (by positivity)]
      have := hmp 39 (by norm_num)
      calc (m : ℝ) ^ 9 * (m : ℝ) ^ 30 = (m : ℝ) ^ 39 := by ring
        _ ≤ 1 * S := by linarith
    linarith

theorem parameter_existence_bounds {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (h_one_le_pow_19 : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_w_c_inv_g : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (h_log_decomposition : Real.log m ≤ ℓ) (h_p_adic_exp : ℓ ≤ m)
    (h_power_bound_6 : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (m_div_four_minus_one m)) (hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S)
    (h_m_pow_four_le_s : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (transition_matrix_existence : (0 : ℝ) < k) (h_k_bound : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((iterative_update_exists_gamma B : ℕ) : ℝ) ≤ Real.sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ sieve_weight_factor m wd r B / k ∧ sieve_weight_factor m wd r B ^ c ≤ Y ∧ sieve_weight_factor m wd r B ^ 3 ≤ G ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (iterative_update_exists_gamma B : ℝ) / S) ≤ 1 / 2 ∧
      (iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨etale_lifting_3, b_mul_m_eq_one⟩ := Finset.mem_Icc.mp hB
  have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at h_one_le_pow_19 ⊢; linarith)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_one_le_pow_19
  have hm0 : (0 : ℝ) < m := by linarith
  have nonneg_l : (0 : ℝ) ≤ ℓ := by linarith
  have h_nonneg_val_2 : (0 : ℝ) < wd := by linarith
  have b_le_approximation : B ≤ m := by unfold m_div_four_minus_one at b_mul_m_eq_one; omega
  have term_mbhsor : (B : ℝ) ≤ m := by exact_mod_cast b_le_approximation
  have g_double_upper_bound : (2 : ℝ) ≤ B := by exact_mod_cast etale_lifting_3
  have log_b_nonneg : Real.log B ≤ ℓ := (Real.log_le_log (by linarith) term_mbhsor).trans h_log_decomposition
  have hN := opaque_quantity_bounded_by_log etale_lifting_3 hℓ log_b_nonneg
  obtain ⟨h_w_nonneg, hW⟩ := log_product_bounded etale_lifting_3
  obtain ⟨h_lower_bound_26, two_sided_bound⟩ := opaque_function_two_sided_bound h_one_le_pow_19 etale_lifting_3 b_mul_m_eq_one hr h_nonneg_val_2
  rw [Real.coe_toNNReal _ h_w_nonneg]
  have h_sieve_factor_nonneg : 0 ≤ sieve_weight_factor m wd r B := by linarith
  have h_sieve_weight_bound : sieve_weight_factor m wd r B ≤ 2 * m * wd := by
    have h1 : 3 * m * wd / B ≤ 3 * m * wd / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) g_double_upper_bound
    have h2 : (0 : ℝ) ≤ m * wd := by positivity
    linarith
  have b_sq_le_m_sq : (B : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) term_mbhsor 2
  have mem_adjoin_inverse_eval : (iterative_update_exists_gamma B : ℝ) ≤ 91 * (m : ℝ) ^ 2 * ℓ := by
    have := mul_le_mul_of_nonneg_right b_sq_le_m_sq nonneg_l
    linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ iterative_update_exists_gamma B := Nat.cast_nonneg _
  have h_size_component_2 : Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B * iterative_update_exists_gamma B ≤ 910 * ℓ := by
    have h1 := mul_le_mul hW hN valuation_bound_submodule_2 (by positivity)
    have h2 : 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) = 910 * ℓ := by
      field_simp; ring
    linarith
  have m_ge_three : 91 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have exponential_inverse_for_level_two : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hm1 hm0.le
    linarith
  have h_pow_le_16 : 91 * (m : ℝ) ^ 2 * ℓ ≤ 91 * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_p_adic_exp (by positivity : (0 : ℝ) ≤ 91 * (m : ℝ) ^ 2)
    linarith
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2) h_w_c_inv_g
    linarith
  have kronecker_delta_eq_m : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
    rw [pow_succ _ 2]; linarith
  have hmm : 200 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show (200 : ℝ) ≤ m by linarith) hm0.le
    rw [sq]; linarith
  have one_le_pow_eighteen : 18200 * (m : ℝ) ≤ S := by linarith
  have h_weight_bound_5 : sieve_weight_factor m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right exponential_inverse_for_level_two h_nonneg_val_2.le
    linarith
  refine ⟨by omega, by unfold m_div_four_minus_one at b_mul_m_eq_one; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [le_div_iff₀ transition_matrix_existence]
    linarith
  · refine (pow_le_pow_left₀ h_sieve_factor_nonneg ?_ c).trans hXY
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd))
    linarith
  · calc sieve_weight_factor m wd r B ^ 3 ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 3 := pow_le_pow_left₀ h_sieve_factor_nonneg h_weight_bound_5 3
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ G := hG
  · have integrality_adjoint_kernel : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) g_double_upper_bound 2
      norm_num at this ⊢; linarith
    have h1 : 10 / (B : ℝ) ^ 2 ≤ 10 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) integrality_adjoint_kernel
    linarith
  · have h1 : Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B * (10 * (iterative_update_exists_gamma B : ℝ) / S) =
        10 * (Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B * iterative_update_exists_gamma B) / S := by ring
    rw [h1, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h_p_adic_exp (by norm_num : (0 : ℝ) ≤ 18200)
    linarith
  · have norm_nonneg_z : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 := by positivity
    have h_pow_nonneg_10 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg  nonneg_l c
    have s1 : (iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r    B ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd) :=
      mul_le_mul mem_adjoin_inverse_eval h_sieve_weight_bound h_sieve_factor_nonneg (by positivity)
    have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s1 norm_nonneg_z) h_pow_nonneg_10
    have e1 : (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m     * wd) * (2 * m * ℓ ^ 2) * ℓ ^ c =
        364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3) :=   by ring
    have cancellation_mod_three := mul_le_mul_of_nonneg_left h_power_bound_6 (by positivity : (0 : ℝ) ≤ 364 * (m : ℝ) ^ 4 * wd)
    have hA : (2 : ℝ) ≤ (m : ℝ) ^ 3 * wd ^ 3 :=   by
      have h1 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by linarith
      have h2 : (1 : ℝ) ≤ wd ^ 3 := one_le_pow₀   h_w_c_inv_g
      have := mul_le_mul h1 h2 (by norm_num) (by  positivity)
      linarith
    have existence_bound_nat_param := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd)
    have e2 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256  * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^ 3 * wd ^ 3)) := by ring
    have g_inverse_lipschitz : 364 * (m : ℝ) ^ 4 * wd * m = 364 * ((m : ℝ) ^ 5 * wd) := by ring
    have h_log_height_nonneg_3 : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd := by positivity
    calc (iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r B *     (2 * m * ℓ ^ 2) * ℓ ^ c
        ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd)   * (2 * m * ℓ ^ 2) * ℓ ^ c := s2
      _ = 364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3)    := e1
      _ ≤ 364 * (m : ℝ) ^ 4 * wd * m := cancellation_mod_three
      _ = 364 * ((m : ℝ) ^ 5 * wd) := g_inverse_lipschitz
      _ ≤ 256 * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^    3 * wd ^ 3)) := by linarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := e2.symm
      _ ≤ G := hG

end sieve_sum_log_bounds
end additive_combinatorics_sieve

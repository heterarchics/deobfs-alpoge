module
public import Proofs.field_sieve_main_hypothesis
public import Proofs.galois_field_major_prop
public import Proofs.multiplicity_approximation_transfer
public import Proofs.sieve_bound_monotonicity
public import Proofs.hardness_param_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
namespace sieve_sum_log_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.CoefficientData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem hardness_reduction_transfer {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} {β : L ≃ₐ[ℚ] L} (hreg : w.ultrafilter_growth_data ω S G) (h_one_le_pow_19 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k)
    (h_nonneg_val_2 : 0 < wd) (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (h_complexity_bounds : w.parameter_size_constraints_complexity_degree_bounds ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (h_param_constraints_6 : w.parameter_size_constraints_complexity_degree_bounds ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (monic_proof : (h : ℝ) ≤ 14 * m) (h_mem_filter_5 : (m : ℝ) ^ 50 ≤ S)
    (h_mem_ideal : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (h_ideal_gen_prop : T ≤ G / 2)
    (h_pow_nonneg_7 : 4 * S ^ 47 ≤ wd) (h_nonneg_m_l : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (has_fderiv_series : w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (sieve_sum_expression m k wd r μ i).toNNReal) β (fun _ => q₁)
      H₀ e₀) :
    w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd r μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have h_height_bound_10 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_one_le_pow_19
  have hm0 : (0 : ℝ) < m := by linarith
  have h_cubed_le_g : S ^ 50 ≤ G := hreg.1.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_mem_filter_5
  have m_le_s : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := additive_combinatorics_sieve.sieve_sum_log_bounds.threshold_at_least_two_sieve_sum_log_bounds h_one_le_pow_19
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
    apply additive_combinatorics_sieve.sieve_sum_log_bounds.fourth_root_bound_sieve_sum_log_bounds (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, decreasing_truncated_sequence_prop (2 * m) ((fun (_ : Nat.Primes) i μ => (sieve_sum_expression m k wd r μ i).toNNReal) P) :=
    fun _ _ => additive_combinatorics_sieve.sieve_sum_log_bounds.decreasing_truncated_seq_nonneg_result h_one_le_pow_19 hk h_nonneg_val_2 hr0
  have a_bounded_by_theta : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (sieve_sum_expression m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ six_log_four_b_plus_one (m_div_four_minus_one m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (sieve_sum_expression_nonneg m k wd r μ i)]
    exact additive_combinatorics_sieve.sieve_sum_log_bounds.partial_sieve_sum_bounded_by_log_threshold h_one_le_pow_19 hk h_nonneg_val_2 hr0 μ i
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
  have hL := additive_combinatorics_sieve.Field.field_galois_approximation.amplification_step w hreg h4_def h_defect_lower_bound log_sum_height_bound hq₁ h_complexity_bounds h_param_constraints_6 ha a_bounded_by_theta hB he has_fderiv_series
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd r μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (sieve_sum_expression m k wd r μ i).toNNReal) P i μ : ℝ) / six_log_four_b_plus_one (m_div_four_minus_one m) - α))) := by
    funext P α i μ
    rw [additive_combinatorics_sieve.sieve_sum_log_bounds.toNNReal_min_formula]
    simp only [Real.coe_toNNReal _ (sieve_sum_expression_nonneg m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine additive_combinatorics_sieve.Field.field_galois_approximation.sieve_sum_log_bounds.monotone_in_B_e hL ?_ ?_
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

end sieve_sum_log_bounds
end additive_combinatorics_sieve.Field.field_galois_approximation
